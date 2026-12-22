# Your Agent's Memory Test Has an Expiry Date

How Far a Passed Test Covers a Memory That Keeps Growing. Nageswar Keetha, BigGraph AI.

[Paper (PDF)](memory-test-expiry.pdf) · [LaTeX source](memory-test-expiry.tex)

If an AI agent's memory passes its test today, how much can it grow before that test stops counting? The paper gives a guarantee for a fixed set of questions and a fixed way of scoring, when new memories are independent draws from the tested source. It covers finding the evidence, not what the agent does with it.

## Code

Python 3.9 or later, with numpy and scipy (and matplotlib for the figure). No language model is called. Run everything from the folder that contains `code/` and `data/`.

| Script | What it does | Data |
|---|---|---|
| `code/theorem_checks.py` | Checks of Theorems 1 to 6, and Theorem 3 on real chats | LoCoMo |
| `code/base_store_checks.py` | Theorems 1 to 3 with fixed rivals, and Theorem 4 with finite question sets | none |
| `code/frozen_checks.py` | Expiry tables, drift allowance, Theorem 7 | none |
| `code/memory_growth_check.py` | A simple graph memory against the plain-memory formula | LoCoMo |
| `code/graph_lead.py` | Table 2 | HippoRAG question sets |
| `code/graph_rules.py words` (or `names`) | Table 3 and the shuffled orders | HippoRAG question sets |
| `code/replay/replay.py plain 40000 40000` | One row of Table 4 (`plain` or `graph`, base store, test window) | AskUbuntu |
| `code/replay/replay.py plain 40000` | One row of Table 5 (`plain` or `graph`, cutoff) | AskUbuntu |
| `code/make_figure.py` | Figure 1 | none |

`code/replay/protocol.md` holds the rules of the replay. Its addendum was written after the results of the first design were known. `replay_results_fixed_first.jsonl` holds the results behind Table 4, and `replay_results.jsonl` those behind Table 5.

## Data

The data belongs to others and is not included. Download it into these folders:

- `data/locomo/`: `data/locomo10.json` from [snap-research/locomo](https://github.com/snap-research/locomo)
- `data/hipporag/`: `musique`, `2wikimultihopqa` and `hotpotqa` (`.json` and `_corpus.json`) from `reproduce/dataset` in [OSU-NLP-Group/HippoRAG](https://github.com/OSU-NLP-Group/HippoRAG)
- `data/askubuntu/`: `text_tokenized.txt.gz` and `train_random.txt` from [taolei87/askubuntu](https://github.com/taolei87/askubuntu)
