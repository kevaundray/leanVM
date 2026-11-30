# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place where the honest parties hash. For leanVM this is only the verifier's hashing (its Fiat-Shamir sponge and Merkle openings): the relation proved keeps the real Keccak-f[1600], in the `KECCAK` instruction (`ValidExecution`), the statement digest (`statementDigest`) and the guest's checks (`NodeRelation`: `verifyDeferred`, `batch`, `verifyWithKeccak`). The model's permutation is independent of the Keccak-f[1600] a program computes, so the bound does not rule out attacks through a program that computes the verifier's own hash (KRS-style Fiat-Shamir attacks), such as the guest, which verifies its children. For leanVM this is the Fiat-Shamir heuristic, for programs that do not compute the verifier's hash.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from no theorem, and not from assumption 1 alone: it needs knowledge soundness for a relation that itself computes the verifier's hash, a stronger assumption.

## The rest

- Classical adversaries only, no quantum security.
- No Keccak-256 collision is found in the guest's execution.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^17` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
