# Replay in time order: protocol (written 2026-12-22, before any retrieval result was seen)

Data: AskUbuntu questions, 2014 dump, github.com/taolei87/askubuntu (167,765 posts). Post IDs are given out in order of posting, so ID order is taken as arrival order. The text is as it stood in 2014, and deleted posts are missing. No model is called and nothing is paid.

Known before writing this: only the number of posts and the number of duplicate pairs before each cutoff.

1. Memory = posts in ID order. Cutoffs n = 10,000, 20,000, 40,000 (PRIMARY), 80,000 posts.
2. Test questions = posts that users marked as a duplicate, where the question and at least one marked duplicate are both before the cutoff. At most 1,000 (plain) or 500 (graph), random with seed 0. The question is the post's title. Its own post is taken out of the memory.
3. Evidence = its best-scoring marked duplicate stored at the cutoff. Other marked duplicates never count as rivals. Unmarked duplicates do.
4. Plain memory: BM25 (k1 = 1.2, b = 0.75) on title and body, word weights and mean length from the store at the cutoff, then fixed.
5. Graph memory: word links, PageRank with alpha = 0.5, frozen on the first 80% of the store (evidence must be in it). The last 20% are the fresh holdout h. Word weights from the frozen part. Cutoffs 10,000 and 40,000 (PRIMARY).
6. Promise: Theorem 3 with delta = 5%, eta = 2%, rho = 95%, first now, top five later. M follows from n (plain) or h (graph).
7. Primary outcome: is the realized share in the top five after the next M real posts at least (A - 0.02) * 0.95?
8. Also reported: the share still first after the Theorem 3 growth for "first, stays first"; the same promise with the posts in 200 random orders; how often posts outrank the evidence before and after the cutoff (drift); shares beyond expiry, up to the last post.
9. All cutoffs are reported, whatever they show.

# Addendum (2026-12-22, after the results above and the author's review, before any result of the runs below)

The runs above choose the questions and evidence, and fit the word weights, on the same posts that serve as the test sample. They show what the formula gives, not an instance of Theorem 3. The runs below fix all of these first.

10. Base store = the first B posts. Questions, evidence and all scoring (word weights, mean length, frozen graph) come from the base store only, by the rules above. Both posts of a pair must be in the base store. Base posts that outrank the evidence are counted as fixed rivals.
11. Test window = the next h posts, not used for anything else. Growth = the M posts after it, with M from Theorem 3 (same delta, eta, rho).
12. (B, h): keyword (10,000, 10,000), (20,000, 20,000), (40,000, 40,000) MAIN, (80,000, 60,000). Frozen graph (20,000, 20,000), (40,000, 40,000) MAIN.
13. Primary outcome as in 7. All runs are reported.
14. Ratio = outranking rate in the growth period over that in the test window, for questions with fewer than 20 base rivals (chosen from the base store only). It is compared with 1,000 random orders of the window and growth posts.
15. For the first design, the same ratio is compared with 1,000 random orders in which the top-20 selection is repeated each time.
16. Labels are those of 2014, so which pairs are known to be duplicates is still hindsight.
