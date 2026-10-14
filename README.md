# rIC3 for mc-hammer

[![License](https://img.shields.io/badge/License-BSD_3--Clause-blue.svg)](https://opensource.org/licenses/BSD-3-Clause)

The [rIC3](https://github.com/gipsyh/rIC3) hardware model checker (commit `7d3c937`), reduced to
what mc-hammer uses: `ric3 check` on AIGER models with the bit-level engines. The BTOR2 and
word-level engines, the RTL project flow (`ric3 run`, Yosys), and CIll are left out.

### HWMCC
rIC3 achieved first place in both the bit-level track and the word-level bit-vector track at the 2024 and 2025 Hardware Model Checking Competition ([HWMCC](https://hwmcc.github.io)).

### Install From Source
rIC3 can be compiled on both Linux and macOS.

- Install the Rust compiler, Clang, CMake, and Make
- Clone the repository: `git clone --recurse-submodules https://github.com/JLaumen/rIC3-mc-hammer`
- Build `cd rIC3-mc-hammer && cargo b --release`
- Run `cargo r --release -- check <AIGER> portfolio`
- Install `cargo install --path .`

### Usage
- 16-threads Portfolio ```ric3 check <AIGER> portfolio```
- single-thread IC3 ```ric3 check <AIGER> ic3```

### Publications
- [CAV2025] [The rIC3 Hardware Model Checker](https://doi.org/10.1007/978-3-031-98668-0_9)
- [CAV2025] [Deeply Optimizing the SAT Solver for the IC3 Algorithm](https://doi.org/10.1007/978-3-031-98668-0_12)
- [DAC2024] [Predicting Lemmas in Generalization of IC3](http://doi.org/10.1145/3649329.3655970)
- [arXiv] [Extended CTG Generalization and Dynamic Adjustment of Generalization Strategies in IC3](https://arxiv.org/abs/2501.02480)
- [arXiv] [CIll: CTI-Guided Invariant Generation via LLMs for Model Checking](https://arxiv.org/abs/2602.23389)


Copyright (C) 2023 - Present, Yuheng Su (gipsyh.icu@gmail.com). All rights reserved.
