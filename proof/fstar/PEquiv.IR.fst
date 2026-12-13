(* The accepted LLVM IR subset as an abstract syntax tree.

   This is the single definition every other component is measured against:
   the semantics in PEquiv.Sem gives it meaning, and a checker is sound only
   if its verdict implies PEquiv.Equiv.equivalent for the two trees it read. *)
module PEquiv.IR

type ty =
  | TInt : w:pos -> ty
  | TVec : lanes:pos -> w:pos -> ty
  | TPtr : ty

(* The last eight are the intrinsics llvm.{u,s}{max,min} and
   llvm.{u,s}{add,sub}.sat, which take no flags. *)
type binop = | Add | Sub | Mul | And | Or | Xor | Shl | LShr | AShr
             | UMax | UMin | SMax | SMin | UAddSat | USubSat | SAddSat | SSubSat

(* Poison-generating flags. A flag that does not apply to an opcode is ignored. *)
type flags = {
  nuw : bool;
  nsw : bool;
  exact : bool;
  disjoint : bool;
  nneg : bool;
  samesign : bool;
}

let no_flags : flags =
  { nuw = false; nsw = false; exact = false; disjoint = false; nneg = false; samesign = false }

type pred = | Eq | Ne | Ugt | Uge | Ult | Ule | Sgt | Sge | Slt | Sle

(* IEEE 754 binary64 comparison predicates (LLVM fcmp). *)
type fpred =
  | FFalse | FOeq | FOgt | FOge | FOlt | FOle | FOne | FOrd
  | FUeq   | FUgt | FUge | FUlt | FUle | FUne | FUno | FTrue

(* The operation of llvm.vector.reduce.<op> on integer vectors. *)
type redop = | RAdd | RAnd | ROr | RXor | RUMax | RUMin | RSMax | RSMin

type castop = | ZExt | SExt | Trunc

(* Integer intrinsics with one operand: llvm.bswap, llvm.ctpop and llvm.abs, whose
   flag is is_int_min_poison. *)
type unop = | Bswap | Ctpop | Abs : int_min_poison:bool -> unop

type operand =
  | OReg : nat -> operand
  | OInt : nat -> operand            (* scalar constant, or a splat at a vector type *)
  | OVec : list nat -> operand       (* per-lane constants, lane 0 first *)
  | OPoison : operand

(* range(iN lo, hi): the wrapping interval [lo, hi). A value outside it is poison. *)
type range = option (nat & nat)

type instr =
  | IBin : dst:nat -> op:binop -> fl:flags -> t:ty -> a:operand -> b:operand -> instr
  | ICmp : dst:nat -> p:pred -> fl:flags -> t:ty -> a:operand -> b:operand -> instr
  | ICast : dst:nat -> op:castop -> fl:flags -> from:ty -> a:operand -> into:ty -> instr
  | IBitcast : dst:nat -> from:ty -> a:operand -> into:ty -> instr
  | ISelect : dst:nat -> ct:ty -> c:operand -> t:ty -> a:operand -> b:operand -> instr
  (* lg: the load promises an address that is a multiple of 2^lg (align 2^lg). The buffer
     starts at an address aligned to 16, so up to lg = 4 the offset decides it. *)
  | ILoad : dst:nat -> t:ty -> p:operand -> lg:nat -> instr
  (* Constant non-negative byte offset from a pointer. *)
  | IGep : dst:nat -> inbounds:bool -> p:operand -> off:nat -> instr
  (* Byte offset given by an integer operand of type it, read as signed
     (getelementptr i8 with a variable index). *)
  | IGepV : dst:nat -> inbounds:bool -> nuw:bool -> p:operand -> it:ty -> idx:operand -> instr
  | ICttz : dst:nat -> t:ty -> a:operand -> zero_is_poison:bool -> arg_range:range -> res_range:range -> instr
  | IFreeze : dst:nat -> t:ty -> a:operand -> instr
  (* Folds the lanes of a vector of type t into one scalar of the lane width. *)
  | IReduce : dst:nat -> op:redop -> t:ty -> a:operand -> instr
  | IUn : dst:nat -> op:unop -> t:ty -> a:operand -> instr
  (* llvm.fshl (left) and llvm.fshr on a scalar: the funnel a:b shifted by c mod w. *)
  | IFsh : dst:nat -> left:bool -> t:ty -> a:operand -> b:operand -> c:operand -> instr
  (* llvm.ucmp and llvm.scmp: -1, 0 or 1 at type into, comparing scalars of type from. *)
  | ICmp3 : dst:nat -> signed:bool -> from:ty -> a:operand -> b:operand -> into:ty -> instr
  (* A CRC instruction (ARMv8 CRC32[C]{B,H,W,X}, x86 SSE4.2 CRC32): the low n bits of b, of type dt,
     go into the low 32 bits of a, of type rt, with the reflected polynomial poly. *)
  | ICrc : dst:nat -> poly:nat -> rt:ty -> a:operand -> dt:ty -> b:operand -> n:nat -> instr
  (* udiv (signed false, rem false), sdiv, urem, srem on scalars; exact applies to udiv and sdiv.
     Kept apart from IBin because a division can be undefined, which no IBin operator is. *)
  | IDiv : dst:nat -> signed:bool -> rem:bool -> exact:bool -> t:ty -> a:operand -> b:operand -> instr
  (* The range attribute on the result of a call (other than cttz, which carries its own): the
     lanes of a outside r are poison. The translator writes it right after the call, with the
     call's register as both dst and a. *)
  | IRange : dst:nat -> t:ty -> a:operand -> r:range -> instr
  (* The noundef attribute on a call argument or result: undefined behaviour if any lane of a
     is poison; otherwise leaves the environment unchanged. *)
  | INoundef : t:ty -> a:operand -> instr
  (* IEEE 754 binary64 floating-point comparison on two 64-bit bit-patterns, yielding i1. *)
  | IFCmp : dst:nat -> p:fpred -> a:operand -> b:operand -> instr
  (* NEON TBL (llvm.aarch64.neon.tbl1 .. tbl4): the tables are <16 x i8> vectors, read as one
     table of 16 bytes each; each lane of idx, of type t (<8 x i8> or <16 x i8>), selects a byte
     of it, or 0 past its end. *)
  | ITbl : dst:nat -> t:ty -> tables:list operand -> idx:operand -> instr
  (* A local object of size bytes (alloca). Its state lives in the environment under the register
     cell, which no other instruction defines: lane 0 is 1 while the object is alive and 0 while it
     is dead, lanes 1 .. size are its bytes. dst gets a slot pointer to its first byte: the offset
     into the object as a 64-bit integer. The object is alive from the start unless the function
     marks its lifetime (live false, which LLVM makes dead until llvm.lifetime.start). The
     translator resolves which object a pointer addresses, and lets slot pointers reach only the
     instructions below. *)
  | IAlloca : dst:nat -> cell:nat -> size:nat -> live:bool -> instr
  (* llvm.lifetime.start (start true) or llvm.lifetime.end on the object of cell. *)
  | ILife : cell:nat -> start:bool -> instr
  (* getelementptr from the slot pointer p (an i64) by the byte offset idx, of type it, read as
     signed: the counterpart of IGepV for the object of cell. *)
  | ISlotGep : dst:nat -> cell:nat -> inbounds:bool -> nuw:bool -> p:operand -> it:ty -> idx:operand -> instr
  (* load of type t through the slot pointer p from the object of cell, with align 2^lg. *)
  | ISlotLoad : dst:nat -> cell:nat -> t:ty -> p:operand -> lg:nat -> instr
  (* store of v, of type t, through the slot pointer p into the object of cell, with align 2^lg. *)
  | IStore : cell:nat -> t:ty -> v:operand -> p:operand -> lg:nat -> instr

type phi = {
  phi_dst : nat;
  phi_ty : ty;
  phi_in : list (nat & operand);     (* predecessor block index, value *)
}

type terminator =
  | TRet : t:ty -> v:operand -> terminator
  | TBr : target:nat -> terminator
  | TCondBr : c:operand -> if_true:nat -> if_false:nat -> terminator
  | TSwitch : w:pos -> c:operand -> default:nat -> cases:list (nat & nat) -> terminator

type block = {
  phis : list phi;
  body : list instr;
  term : terminator;
}

(* Parameter i is register i. Block 0 is the entry block. *)
type func = {
  params : list ty;
  ret_range : range;
  blocks : list block;
}
