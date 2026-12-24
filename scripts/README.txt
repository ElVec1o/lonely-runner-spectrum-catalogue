verify_all.sh: build the release binary, re-verify every row of every table in data/ and every certificate in certs/.
Exit code 0 only if everything verifies. About three minutes on one core.
