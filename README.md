# Automated Reasoning for Cryptography

**University at Albany — INSuRE+E Team 1**\
Yujung Hwang · Shreyak Karmacharya · Antonio Musumeci · Cameron Shaeffer\
Problem Mentor: Matt Benke · Faculty Advisor: Dr. Sanjay Goel

We take **Cryptol** specifications of block ciphers through **SAW** into the **Rocq** proof assistant and prove them
correct there.

> **Main result.** Rocq proves that **AES-128 in CBC mode** decrypts back to the
> original message, for any number of blocks, any key and any IV. The AES-128
> in the proof is the one SAW extracted from Cryptol, and the proof assumes
> nothing except SAW's `error` placeholder. One command replays everything
> from a clean clone.

![Project Pipeline](img/pipeline.png)

**Contents:** [At a glance](#at-a-glance) · [Pipeline](#the-pipeline) ·
[Progression](#project-progression) · [Quick start](#quick-start) ·
[What is proved](#what-is-proved) · [Rocq](#rocq) ·
[Layout](#repository-layout) · [Limitations](#findings-and-limitations) ·
[Isabelle](#isabelle) · [Records](#experiment-records) ·
[Contributing](#contributing)

---

## At a glance

| | |
| --- | --- |
| **Proved** | Decryption recovers the plaintext for ECB, for CBC, and for AES-128 in CBC mode |
| **Trusted base** | Rocq's kernel plus one axiom, `error`, which SAW uses as an out-of-bounds default that is never reached |
| **Reproduce** | `REPLAY_NAME=<your-name> ./replay.sh`, about 2 to 3 minutes after the first build |
| **Verified on** | Ubuntu 24.04 (WSL2) and macOS 26 (Apple silicon) |
| **Toolchain** | SAW **1.6** (`ghcr.io/galoisinc/saw:1.6`, includes Cryptol), Rocq **9.1.1**, Docker |

## The pipeline

```
examples/*.cry     Cryptol spec: encrypt, decrypt, and @assume / @guarantee properties
      │
      │  SAW 1.6, write_rocq_cryptol_module        (saw/extract_rocq.saw)
      ▼
outputs/rocq/*.v   generated Rocq, committed and never hand-edited
      │
      │  + rocq/**/*.v  hand-written proofs of the @guarantee properties
      ▼
Rocq 9.1.1         checks every proof; Print Assumptions lists only `error`
```

A Cryptol mode such as CBC is written against an abstract cipher. Its
`@assume` properties say what the cipher must satisfy (for example, `decipher`
undoes `encipher`), and its `@guarantee` properties say what the mode promises
in return (decrypting an encryption gives the message back). SAW translates
both into Rocq, where we prove the guarantees from the assumptions. For AES, we
then prove the assumption itself about the extracted AES-128, so nothing is
left assumed.

## Project progression

The project began as a toolchain study and ended with a full proof for a real
cipher.

| # | Stage | What we did | Outcome | Date |
| --- | --- | --- | --- | --- |
| 1 | Toolchain | `Example.cry` (ring laws) → SAW → Isabelle | `Example.thy` extracted; no Isabelle proof attempted | 2026-09-23 |
| 2 | ECB | Made the mentor's `ECBValid` example replayable with one script | Proved; generated Rocq is byte-identical to the mentor's | 2026-10-31 |
| 3 | CBC | Wrote a CBC spec SAW can extract (`scanl`, no recursion) | Proved for any cipher; the XOR assumption is proved for bit-vector blocks | 2026-10-31 |
| 4 | AES-128 | Adapted Galois's `AES.cry` so SAW can extract it | Proved equal to the original with z3; FIPS-197 test vectors pass | 2026-11-22 |
| 5 | AES-128 in CBC | Proved AES block recovery step by step and plugged it into CBC | **Proved with no hypotheses; only axiom `error`** | 2026-12-02 |

Details of each stage are under [Experiment records](#experiment-records).

## Quick start

Prerequisites: Docker, and on Windows a WSL2 Ubuntu shell. See
[docs/setup.md](docs/setup.md). Run everything from the repository root in
Bash (WSL/Ubuntu on Windows, not PowerShell).

```bash
git clone https://github.com/HwnagYujeong0808/automated-reasoning-cryptography.git
cd automated-reasoning-cryptography
REPLAY_NAME=<your-name> ./replay.sh
```

A passing run ends with:

```
ECB and CBC validated in 95s; only axiom: error.
```

and exits 0. The message names ECB and CBC, but the run covers every proof,
AES-128 included. The first run builds a 6 GB Rocq image (about 13 minutes on
16 cores). The full transcript goes to `results/replay-<your-name>.log`.

| Step | What runs | Where |
| --- | --- | --- |
| 1 | Pull SAW, build the Rocq image | `ghcr.io/galoisinc/saw:1.6`, `rocq/saw-core-rocq.Dockerfile` |
| 2 | Generate SAW's Rocq support library | `saw-script` v1.6, cloned to `.cache/` |
| 3 | Extract ECB, CBC and AES with `write_rocq_cryptol_module` | `saw/extract_rocq.saw` → `outputs/rocq/` |
| 4 | Compile the library, the generated files and the proofs | `rocq/_RocqProject`, `rocq/ECB/`, `rocq/CBC/` |

The script stops with an error if a step fails, if the extracted files differ
from the committed `outputs/rocq/`, or if any proof rests on an axiom other
than `error`. To run one step by hand, copy its `docker` line out of
`replay.sh`.

**Troubleshooting (Windows / WSL2)**

- `docker: command not found` inside Ubuntu: in Docker Desktop, turn on
  Settings → Resources → WSL integration for your distro.
- `docker-credential-desktop.exe: exec format error`: WSL has lost the ability
  to run Windows programs. Run `wsl --shutdown` in PowerShell and restart Docker
  Desktop, or in Ubuntu run
  `sudo sh -c "echo ':WSLInterop:M::MZ::/init:PF' > /proc/sys/fs/binfmt_misc/register"`.

More in [docs/setup.md](docs/setup.md#troubleshooting).

## What is proved

| Mode | Theorem | File | Statement |
| --- | --- | --- | --- |
| ECB | `decrypts_true` | [rocq/ECB/Bool.v](rocq/ECB/Bool.v) | The Cryptol property `decrypts` is `true` for any cipher whose `decipher` undoes `encipher` |
| CBC | `cbc_decrypts`, `decrypts_true` | [rocq/CBC/Proof.v](rocq/CBC/Proof.v), [Bool.v](rocq/CBC/Bool.v) | The same for CBC, given `deciphers` and the XOR law `(a ^ b) ^ b == a` |
| CBC | `cbc_encrypt_cons` | [rocq/CBC/Proof.v](rocq/CBC/Proof.v) | The first ciphertext block is E(P1 ^ IV) and becomes the next IV, which is what separates CBC from ECB |
| CBC on `[w]`-bit blocks | `decrypts_word` | [rocq/CBC/Bool.v](rocq/CBC/Bool.v) | The XOR law is proved, so only `deciphers` is assumed |
| AES-128 | `aes128_block_recovery` | [rocq/CBC/AES128GF.v](rocq/CBC/AES128GF.v) | Decrypting an encrypted block gives the block back, for any key |
| **AES-128 in CBC** | **`aes128_cbc_decrypts_final`** | [rocq/CBC/AES128GF.v](rocq/CBC/AES128GF.v) | **CBC decryption of the CBC encryption gives the plaintext back, for any number of blocks, any key and any IV. No hypotheses.** |

`replay.sh` runs `Print Assumptions` 16 times. Fifteen list only `error`; the
abstract AES argument (`AESAbstract.v`) needs no axiom at all. A passing check
looks like this:

```
Axioms:
error : forall a : Type, Inhabited a -> String.string -> a
```

`error` is the default SAW's `sawAt` returns for an out-of-bounds index, so
the proofs assume only an error that is never reached.

## Rocq

How the proofs are built. The ECB example comes from the problem mentor's
`ECBValid`; see [results/02-rocq-ecb-cbc-yujung.md](results/02-rocq-ecb-cbc-yujung.md)
for the fixes we made to it.

### Files

| File | What it is |
| --- | --- |
| `examples/ECB.cry`, `examples/CBC.cry` | Cryptol specs of the two modes |
| `examples/ECB/Wrapper.cry`, `examples/CBC/Wrapper.cry` | Wrappers that let SAW extract the parameterized modes |
| `examples/AES.cry` | Galois's AES specification, unchanged |
| `examples/AESAdapted.cry` | The same AES rewritten so SAW can extract it |
| `examples/AESEquiv.cry`, `saw/prove_aes_equiv.saw` | Proof that the adapted AES equals the original |
| `examples/CBC/AES128.cry` | CBC instantiated with AES-128 in Cryptol (not extracted, see below) |
| `saw/extract_rocq.saw` | Extracts ECB, CBC and AES to `outputs/rocq/` |
| `outputs/rocq/ECB/Wrapper.v`, `outputs/rocq/CBC/Wrapper.v` | GENERATED Rocq for the modes |
| `outputs/rocq/CBC/AESAdapted.v` | GENERATED Rocq AES-128 |
| `rocq/ECB/Proof.v`, `rocq/CBC/Proof.v` | Proofs that `decrypt` undoes `encrypt` |
| `rocq/ECB/Bool.v`, `rocq/CBC/Bool.v` | Proofs that the Cryptol properties equal `true` |
| `rocq/CBC/AES128Proof.v` | CBC with AES-128 as its cipher, given AES block recovery |
| `rocq/CBC/AESAbstract.v` | Block recovery for any AES-shaped cipher, from the inverse of each step |
| `rocq/CBC/AES128Recovery.v` | Reduces AES-128 block recovery to one statement per step |
| `rocq/CBC/AES128StepProofs.v` | AddRoundKey, ShiftRows, state reshaping, and the links to the extracted code |
| `rocq/CBC/AES128GF.v` | SubBytes and MixColumns in GF(2^8), and the final theorem |
| `rocq/_RocqProject` | Rocq project config; expects `rocq/saw-core/` as a mount point |
| `rocq/saw-core-rocq.Dockerfile` | Rocq image with the libraries SAW's output needs |

### How it works

- **`{ _ }`:** `write_rocq_cryptol_module` refuses parameterized modules.
  `{ _ }` instantiates one as a backtick import, whose type arguments and record
  values are passed on each call. See
  [Instantiation by Parameterizing Declarations](https://galoisinc.github.io/cryptol/3.6.0/Modules.html#instantiation-by-parametrizing-declarations).
- **Assume and guarantee:** each `@assume` property becomes a Rocq
  `Hypothesis`, and each `@guarantee` property a `Theorem`.
- **`bool` vs `Prop`:** SAW extracts a `property` as an ordinary function
  returning `Bool`. `Proof.v` proves Rocq equality of the two sides of the `==`,
  then `Bool.v` shows that Cryptol's `==` is reflexive, so the property is `true`.
- **`fin` on the property:** a mode could run forever on an infinite message, but
  checking equality has to stop. So `fin` and `Eq` sit on each property, not on
  `encrypt` and `decrypt`.
- **Reference, don't vendor:** SAW's support library is generated once from
  `saw-script` v1.6 and mounted at `rocq/saw-core/` at run time. It is not copied
  into this repository.

CBC adds three things to the ECB pattern:

- **`Logic Block`:** a `type constraint` in the `parameter` block gives the spec
  `(^)`, and the `xor_cancels` assumption says `(a ^ b) ^ b == a`. For `[w]`-bit
  blocks Rocq proves this itself (`xor_cancels_word`), so `decrypts_word` assumes
  only `deciphers`.
- **`scanl` instead of recursion:** `encrypt` and `decrypt` both scan over the
  blocks because a self-referencing `cts = ...` definition cannot be extracted.
  `decrypt` keeps a (previous ciphertext, plaintext) pair, which avoids the
  `n + 1 == 1 + n` cast that `take ([iv] # cts)` would add.
- **`cbc_encrypt_cons`:** round-tripping alone does not separate CBC from ECB, so
  this theorem also pins down C1 = E(P1 ^ IV), with C1 as the next IV.

### AES-128 in CBC mode

```
aes128_cbc_decrypts_final                        AES128GF.v
├── CBC recovers the plaintext, given block recovery
│                                                AES128Proof.v, using the CBC proof in Bool.v
└── AES-128 block recovery                       AES128GF.v
    ├── abstract argument over the round structure    AESAbstract.v
    ├── reduction to one statement per step           AES128Recovery.v
    ├── links to the extracted aesEncrypt, aesDecrypt AES128StepProofs.v
    └── each step is undone by its inverse
        ├── AddRoundKey, ShiftRows, reshaping         AES128StepProofs.v
        └── SubBytes, MixColumns (GF(2^8))            AES128GF.v
```

- **Adapting AES:** Galois's `AES.cry` uses recursive definitions and an
  infinite key stream, which SAW cannot extract. `AESAdapted.cry` rewrites
  these with `foldl` and `scanl` and leaves the rest unchanged. It passes both
  FIPS-197 test vectors, and `saw/prove_aes_equiv.saw` proves with z3 that its
  key expansion, encryption and decryption equal the original's. `gf28Pow` is
  checked on all 65,536 inputs instead. See
  [results/03-aes-equivalence-proof.md](results/03-aes-equivalence-proof.md).
- **Abstract round structure:** `AESAbstract.v` proves block recovery for any
  cipher shaped like AES, given that each step has an inverse. It never
  mentions the key schedule, so the proof holds for any round keys.
- **Each step:** AddRoundKey is XOR with the same key twice. SubBytes and
  MixColumns are proved by Boolean reflection: the SubBytes inverse is checked
  on all 256 bytes by evaluation, and MixColumns is closed bit by bit with
  `btauto`.
- **Why not extract `CBC/AES128.cry`:** SAW emits an instantiated parameter
  twice under the same name, which Rocq rejects (`encipher already exists`). So
  the CBC wrapper and AES are extracted separately and joined in Rocq.

## Repository layout

```
automated-reasoning-cryptography/
├── README.md
├── replay.sh                  # one command: Cryptol -> SAW -> Rocq, every proof
├── examples/                  # Cryptol specifications (we write these)
│   ├── Example.cry            # training example (ring laws), used for Isabelle
│   ├── ECB.cry, ECB/Wrapper.cry
│   ├── CBC.cry, CBC/Wrapper.cry, CBC/AES128.cry
│   └── AES.cry, AESAdapted.cry, AESEquiv.cry
├── saw/                       # SAW scripts and the docker launcher (we write these)
├── outputs/                   # GENERATED by SAW, committed, never hand-edited
│   ├── rocq/                  # ECB/, CBC/ wrappers and CBC/AESAdapted.v
│   └── isabelle/              # Example.thy
├── rocq/                      # hand-written Rocq proofs and build config
│   ├── ECB/                   # Proof.v, Bool.v
│   └── CBC/                   # Proof.v, Bool.v, and the AES-128 proofs
├── isabelle/                  # hand-written Isabelle material
├── results/                   # experiment records and replay logs
├── docs/                      # setup guide, implementation guide, training notes
└── img/pipeline.png
```

| Path | Contents |
| --- | --- |
| `replay.sh` | Runs the whole Rocq pipeline and checks the result |
| `examples/` | Cryptol specs: `Example.cry`, ECB, CBC, and the AES files |
| `saw/` | `extract_rocq.saw`, `extract_isabelle.saw`, `prove_aes_equiv.saw`, launcher `run-saw.sh` |
| `outputs/rocq/` | Generated Rocq: `ECB/Wrapper.v`, `CBC/Wrapper.v`, `CBC/AESAdapted.v`, `Example.v` |
| `outputs/isabelle/` | Generated Isabelle: `Example.thy` |
| `rocq/` | Hand-written Rocq proofs, `_RocqProject`, the Rocq Dockerfile |
| `results/` | Experiment records (`NN-name-member.md`) and replay logs (`replay-<name>.log`) |
| `docs/` | [Setup](docs/setup.md), [implementation guide](docs/implementation-guide.md), [training notes](docs/training-notes.md) |

`examples/` and `saw/` are **inputs we write**, `outputs/` is **what SAW
produces**, and `results/` is **what happened when we ran it**. Generated
files are committed on purpose: a diff between two members' output, or between
two SAW versions, is evidence about the toolchain. If a generated file ever has
to change for a proof to go through, copy it into `rocq/` or `isabelle/`, edit
the copy, and record what changed and why in `results/`.

## Findings and limitations

What we learned about SAW 1.6's extraction, in the order we hit it:

- **Recursion:** SAW prints `Malformed term`, writes no file, and still exits 0.
  `replay.sh` deletes the old outputs first, so a missing file fails the run.
- **Parameterized modules** need a `{ _ }` wrapper before they can be extracted.
- **Infinite streams** cannot be extracted; AES's key schedule had to become a
  finite `scanl`.
- **Instantiated parameterized modules** are emitted with the parameter
  defined twice, which Rocq rejects. Reported upstream as
  [saw-script#3491](https://github.com/GaloisInc/saw-script/issues/3491).
- **Tactic spelling:** SAW 1.6 writes `solveUnsafeAssumePGeq`, but its library
  defines `solveUnsafeAssumePGEq`. `replay.sh` corrects the spelling. Reported
  upstream as [saw-script#3527](https://github.com/GaloisInc/saw-script/issues/3527).
- **Isabelle:** extraction works, but the generated theory depends on a
  `Cryptol.Cryptol` library that stock Isabelle does not ship. The AES work
  therefore used Rocq, and no Isabelle proof was attempted.

## Isabelle

SAW 1.6's Isabelle extraction is **experimental**. We took it as far as
extraction:

```bash
docker pull ghcr.io/galoisinc/saw:1.6
./saw/run-saw.sh saw/extract_isabelle.saw    # writes outputs/isabelle/Example.thy
```

The generated theory starts with `imports "Cryptol.Cryptol"`, a support library
that is not part of a stock Isabelle install. To go further, find that library
(inside the SAW container or the `saw-script` repository), register it in
`~/.isabelle/Isabelle2024/ROOTS` or with `isabelle jedit -d <dir>`, then:

1. Check that the theory parses and the four definitions look right.
2. Take `add_comm`. Try, in order: `by simp`, `by auto`, `by algebra`,
   `sledgehammer`.
3. Record what worked and how much was manual. A property that is false as
   generated is a finding, not a failure.

Step-by-step instructions are in
[docs/implementation-guide.md](docs/implementation-guide.md) (section 5), and
the run record is
[results/01-isabelle-extraction-antonio.md](results/01-isabelle-extraction-antonio.md).

## Experiment records

| # | Experiment | Member | Date | Extraction | Proof |
| --- | --- | --- | --- | --- | --- |
| 01 | [Cryptol → SAW → Isabelle](results/01-isabelle-extraction-antonio.md) | Antonio | 2026-09-23 | Yes | Not attempted |
| 02 | [Cryptol → SAW → Rocq (ECB, CBC)](results/02-rocq-ecb-cbc-yujung.md) | Yujung | 2026-10-31 | Yes | Yes |
| 03 | [Adapted AES-128 equals the original (SAW, z3)](results/03-aes-equivalence-proof.md) | Shreyak | 2026-11-22 | — | Yes |
| 04 | [AES-128 in CBC mode → Rocq](results/replay-shreyak-environment.log) | Shreyak | 2026-12-02 | Yes | Yes |

New records go in `results/NN-short-name-yourname.md`, copied from
[results/experiment-template.md](results/experiment-template.md). Fill it in
while you run and paste real terminal output; exact error text is what lets
someone else recognize the same failure.

## Contributing

GitHub holds the specs, scripts, generated files and records; the work runs on
your machine in Docker.

```bash
git pull
git checkout -b <name>/<topic>
# run the experiment, write the results file
git add .
git commit -m "Describe what changed"
git push origin <name>/<topic>
```

Then open a pull request into `main`. Before merging, `./replay.sh` should
pass.

---

### Appendix: running SAW by hand

`run-saw.sh` automates the interactive session. To follow the mentor's
original steps:

```bash
CUSER="saw"
WD="/home/$CUSER/$(basename "$PWD")"

docker run --rm -it \
  -u "$CUSER" \
  -v "$PWD:$WD" \
  -w "$WD" \
  -e "CRYPTOLPATH=$WD" \
  ghcr.io/galoisinc/saw:1.6
```

Then at the `sawscript>` prompt:

```
sawscript> Example <- cryptol_load "examples/Example.cry"
sawscript> Example
sawscript> enable_experimental
sawscript> write_isabelle_cryptol_modules [Example] [] "outputs/isabelle"
```

| Command | What it does |
| --- | --- |
| `enable_experimental` | Unlocks experimental commands, including Isabelle extraction; needed in every session |
| `:env` | Lists every command in scope |
| `:h <name>` | Prints help and argument types for one command |
| `:q` | Quits |

Paths typed in SAW are container paths; files appear on the host through the
mount. `CRYPTOLPATH` makes `import`s resolve against the repository. More in
[docs/setup.md](docs/setup.md#troubleshooting).
