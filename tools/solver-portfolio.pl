#!/usr/bin/perl
# solver-portfolio.pl DELAY FIRST [THEN] -- ARGS... CNF PROOF
#
# Runs the SAT solver command FIRST (a string of words) as `FIRST ARGS... CNF PROOF.0`. When it
# has not answered after DELAY seconds, or has failed, THEN starts as well, writing PROOF.1. The
# first of them to answer (status 10 or 20) wins: its proof becomes PROOF, its output (the model)
# is printed, the other is stopped, and its status is the status of this script. When every
# command fails, the status is that of the last one to fail.
#
# The solver is outside what is verified: the checker replays a model and checks a proof, whoever
# wrote them. One configuration is not best everywhere. CaDiCaL's default solves most pairs
# fastest, but a 64-bit srem against the udiv of absolute values takes it more than 150 s and its
# --unsat configuration 4.6 s; --unsat alone made the checked suite's slowest pairs up to 30 s
# slower. Starting the second configuration only after a delay keeps the cost of the easy pairs.
use strict;
use warnings;
use POSIX ();
use Time::HiRes qw(time sleep alarm);

sub usage { die "solver-portfolio: usage: solver-portfolio.pl DELAY FIRST [THEN] -- ARGS... CNF PROOF\n"; }

my $delay = shift @ARGV;
usage() unless defined $delay && $delay =~ /\A[0-9]{1,6}\z/;
my @cmds;
push @cmds, shift @ARGV while @ARGV && $ARGV[0] ne '--';
usage() unless @ARGV && $ARGV[0] eq '--' && @cmds >= 1 && @cmds <= 2;
shift @ARGV;
usage() unless @ARGV >= 2;
my $proof = pop @ARGV;
my @args = @ARGV;

my @pid;      # running child per command, or undef
my @done;     # true once the command has exited
my $last_status = 1;
my $last_failed = 0;

sub out_file { return "$proof.$_[0].log"; }

sub start {
  my ($i) = @_;
  my @words = split ' ', $cmds[$i];
  my $p = fork;
  die "solver-portfolio: fork: $!\n" unless defined $p;
  if ($p == 0) {
    open(STDOUT, '>', out_file($i)) or POSIX::_exit(127);
    open(STDERR, '>&', \*STDOUT) or POSIX::_exit(127);
    exec { $words[0] } @words, @args, "$proof.$i" or POSIX::_exit(127);
  }
  $pid[$i] = $p;
}

sub stop_all {
  my @live = grep { defined } @pid;
  return unless @live;
  kill 'TERM', @live;
  my $until = time + 1;
  while (time < $until) {
    for my $i (0 .. $#cmds) {
      next unless defined $pid[$i];
      $pid[$i] = undef if waitpid($pid[$i], POSIX::WNOHANG()) == $pid[$i];
    }
    last unless grep { defined } @pid;
    sleep 0.02;
  }
  @live = grep { defined } @pid;
  kill 'KILL', @live if @live;
  waitpid($_, 0) for @live;
  @pid = ();
}

sub clean {
  for my $i (0 .. $#cmds) { unlink "$proof.$i", out_file($i); }
}

for my $sig (qw(INT TERM HUP)) {
  $SIG{$sig} = sub { alarm(0); stop_all(); clean(); exit 128 + 15; };
}
# Unsafe ALRM handler interrupts blocking waitpid(-1, 0) immediately on macOS Perl.
my $alrm_action = POSIX::SigAction->new(sub { die "ALRM\n"; });
$alrm_action->safe(0);
POSIX::sigaction(POSIX::SIGALRM(), $alrm_action);

start(0);
my $second_at = time + $delay;
while (1) {
  if (@cmds == 2 && !defined $pid[1] && !$done[1] && time >= $second_at) {
    start(1);
  }
  my $waiting = grep { !$done[$_] } 0 .. $#cmds;
  last unless $waiting;
  my ($p, $raw, $errno) = (-1, 0, 0);
  eval {
    if (@cmds == 2 && !defined $pid[1] && !$done[1]) {
      my $rem = $second_at - time;
      die "ALRM\n" if $rem <= 0;
      alarm($rem);
    }
    $p = waitpid(-1, 0);
    $raw = $?;
    $errno = $!;
    alarm(0);
  };
  my $err = $@;
  alarm(0);
  if ($p <= 0) {
    if ($err && $err eq "ALRM\n") {
      next;
    }
    die $err if $err;
    last if $p == -1 && $errno == POSIX::ECHILD();
    next;
  }
  die $err if $err && $err ne "ALRM\n";
  for my $i (0 .. $#cmds) {
    next unless defined $pid[$i] && $pid[$i] == $p;
    my $st = $raw >> 8;
    $pid[$i] = undef;
    $done[$i] = 1;
    if ($st == 10 || $st == 20) {
      stop_all();
      rename "$proof.$i", $proof if -e "$proof.$i";
      if (open(my $fh, '<', out_file($i))) { local $/; print <$fh>; close $fh; }
      clean();
      exit $st;
    }
    $last_status = (($raw & 127) ? 128 + ($raw & 127) : $st) || 1;
    $last_failed = $i;
    $second_at = time if $i == 0;
    last;
  }
}
# Every command failed: show what the last one said.
if (open(my $fh, '<', out_file($last_failed))) { local $/; print <$fh>; close $fh; }
clean();
exit $last_status;
