# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- leanXMSS and leanSPHINCS are proved for one key (`StronglyUnforgeable`, `Statement/SufCma.lean`). Against `N` keys, the generic reduction to one key guesses the attacked key and itself computes the other keys' key generation and signing, which the one-key game charges to `q`: the bound becomes `N · (q + h + slack) · 2^-127`, `h` those calls, so `(q + h + slack) · 2^-107` at `2^20` keys.
- No Keccak-256 collision is found in the guest's execution.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^17` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
