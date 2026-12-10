#!/usr/bin/perl
# run-limited.pl SECONDS COMMAND [ARGS...]
#
# Runs COMMAND in a process group of its own and waits for it. When it is still running after
# SECONDS, the whole group gets SIGTERM, then SIGKILL a second later, and the exit status is 142
# (as for SIGALRM). Killing only COMMAND, as `alarm; exec` did, left the SAT solver it had started
# running with no parent, holding the caller's output pipe open.
use strict;
use warnings;
use POSIX ();

my $limit = shift @ARGV;
die "run-limited: usage: run-limited.pl SECONDS COMMAND [ARGS...]\n"
  unless defined $limit && $limit =~ /\A[1-9][0-9]{0,6}\z/ && @ARGV;

my $pid = fork;
die "run-limited: fork: $!\n" unless defined $pid;
if ($pid == 0) {
  setpgrp(0, 0);
  exec { $ARGV[0] } @ARGV or POSIX::_exit(127);
}
# Also from the parent, so the group exists before the alarm can fire.
setpgrp($pid, $pid);

my $timed_out = 0;
local $SIG{ALRM} = sub {
  if ($timed_out) { kill 'KILL', -$pid; return; }
  $timed_out = 1;
  kill 'TERM', -$pid;
  alarm 2;
};
# Pass an interrupt of this runner on to the group.
for my $sig (qw(INT TERM HUP)) {
  $SIG{$sig} = sub { kill 'TERM', -$pid; kill 'KILL', -$pid; exit 128 + 15; };
}
alarm $limit;
my $status;
while (1) {
  my $done = waitpid($pid, 0);
  if ($done == $pid) { $status = $?; last; }
  next if $! == POSIX::EINTR;
  die "run-limited: waitpid: $!\n";
}
alarm 0;
# Whatever the command left in its group (the solver) goes too.
kill 'TERM', -$pid;
if ($timed_out) {
  select(undef, undef, undef, 1);
  kill 'KILL', -$pid;
  exit 142;
}
kill 'KILL', -$pid;
exit(($status & 127) ? 128 + ($status & 127) : $status >> 8);
