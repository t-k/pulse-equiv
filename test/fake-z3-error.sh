#!/usr/bin/env bash
# Stand-in solver: reports an error for one command and still answers every query "unsat".
echo '(error "line 3 column 1: invalid command")'
echo unsat
echo unsat
echo unsat
