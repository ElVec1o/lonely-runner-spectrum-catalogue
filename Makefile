# Convenience wrapper; cargo is the primary build tool.
.PHONY: build test verify
build:
	cargo build --release
test:
	cargo test
verify:
	scripts/verify_all.sh
