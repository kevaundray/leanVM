# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- No Keccak-256 collision is found in the guest's execution.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within `DeployedLimits` (`Statement/LeanVmGuestCompleteness.lean`): at most 16 children, `2^17` claims in the children's lists, 2048 raw leanXMSS and 512 raw leanSPHINCS signatures. Only the 16 children are enforced (`MAX_RECURSIONS`); the other three are bounds of the proof, within which a run fits `2^30` committed words, which `aggregate` does not check, and past them completeness is not proved.
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
