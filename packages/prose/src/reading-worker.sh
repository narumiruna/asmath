#!/bin/sh
# The server launches this in place of 'lean --worker'. Keep the same toolchain.
unset LEAN_WORKER_PATH
case "$(lean --version)" in
  "Lean (version 4.37.1,"*|"Lean (version 4.38.0-rc2,"*)
    exec lean --run "${0%/*}/ReadingWorker.lean" "$@" ;;
  *) exec lean "$@" ;;
esac
