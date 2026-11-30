# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- No Keccak-256 collision is found in the guest's execution.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^17` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- The aggregate binds its DA claim only through its digest. `AggregateSound` gives a DA claim `⟨root, z⟩` whose digest `daClaimDigest` is the statement's DA digest, not that it is the verifier's root and its membership challenge: that also needs Keccak-256's collision resistance on `daClaimDigest`'s input, which is not among `collisionCandidates`, and the verifier's check of the DA digest is outside `AggregateSound`, so no end statement derives `z` from the root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
