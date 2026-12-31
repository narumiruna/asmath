#!/bin/sh
# Coverage supplies the validated setup for this saved file as data. Consume
# Lean's header before replying, and let the caller verify the requested path.
if [ "$1" = setup-file ]; then
  [ "$3" = - ] && [ "$4" = --no-build ] && [ "$5" = --no-cache ] &&
    [ -n "$PROSE_LAKE_SETUP" ] && IFS= read -r header || exit 1
  printf '%s' "$2" > "${PROSE_LAKE_SETUP%/*}/used" || exit 1
  exec /bin/cat "$PROSE_LAKE_SETUP"
fi

# The server launches this in place of 'lean --worker'. Keep the same toolchain.
unset LEAN_WORKER_PATH
case "$(lean --version)" in
  "Lean (version 4.37.1,"*|"Lean (version 4.38.0-rc2,"*)
    exec lean --run "${0%/*}/ReadingWorker.lean" "$@" ;;
  *) exec lean "$@" ;;
esac
