# Result 03: Adapted AES-128 is equivalent to the original

Date: 2026-11-22. Author: Shreyak.

## Question

`examples/AESAdapted.cry` rewrites five self-referencing definitions of Galois's
`AES.cry` so SAW can extract it to Rocq. Does the adapted AES compute the same
thing as the original?

## Method

`examples/AESEquiv.cry` states the equivalence properties (adapted module against the
original, imported as `Orig`). Terminology follows the mentor: "proven" means a
solver or tactic proof over all inputs; "exhaustively checked" means direct
evaluation of every possible input; other testing is called testing.

## Environment

macOS (Apple silicon), Docker, `ghcr.io/galoisinc/saw:1.6` (amd64 image, run under
emulation), `CRYPTOLPATH=/work/examples`.

## Results

| Property | Status | How |
| --- | --- | --- |
| `PowAgrees` (`gf28Pow`) | Exhaustively checked | All 65,536 inputs, Cryptol REPL (`:exhaust`) |
| `ExpandKeyAgrees` | Proven | z3, `saw/prove_aes_equiv.saw` |
| `EncryptAgrees` | Proven | z3, `saw/prove_aes_equiv.saw` |
| `DecryptAgrees` | Proven | z3, `saw/prove_aes_equiv.saw` |

The three SAW proofs ran in 2 minutes 42 seconds in total and the script exited 0.
`prove_print` prints nothing on success in this SAW version; a false claim stops the
script with a counterexample and a nonzero exit code.

## Why `PowAgrees` is not a solver proof

The original `gf28Pow` recurses on its exponent and stops when it reaches zero.
With a symbolic exponent the solver cannot tell when that happens, so it keeps
unrolling and the container ran out of resources (it ended with no error after
about a minute). The exponent is only 8 bits, so exhaustive checking covers
every case. The original only calls `gf28Pow` with fixed exponents elsewhere
(for example 254 in the S-box), so the other proofs are not affected.

## Negative controls (the solver must reject false claims)

- `x == x + 1` on 8-bit values: rejected, counterexample `x = 0`, exit code 2.
- Key expansion against the original with one key bit flipped
  (`ExpandKey key == Orig::ExpandKey (key ^ 1)`): rejected with a counterexample
  key, exit code 2.
- Adapted encryption against the original decryption: did not finish in the time
  we waited, so it gives no result.

## Reproduce

```
docker run --rm -v "$PWD:/work" -w /work \
  -e CRYPTOLPATH=/work/examples ghcr.io/galoisinc/saw:1.6 \
  saw/prove_aes_equiv.saw
echo "exit code: $?"
```

Exit code 0 and the line `All three equivalence proofs finished.` mean all three proofs held.
