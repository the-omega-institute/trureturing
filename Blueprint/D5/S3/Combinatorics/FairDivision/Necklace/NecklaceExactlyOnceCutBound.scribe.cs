using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.Necklace;

internal sealed class NecklaceExactlyOnceCutBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/FairDivision/Necklace/NecklaceExactlyOnceCutBound.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/alonetal2026fairnecklaces");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every fair flipping sequence of a⁶b²a² c⁶d²c² e⁶f²e² has a row with at least nine cuts.",
        H("The colour-count-plus-two bound for flipping sequences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("necklace-exactly-once-cut-bound-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The first part of Question 4.11"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Question 4.11 in arXiv:2612.09956v1, §4.6, p. 15 asks first whether "
                        + "cut(N) ≤ k+2 for every necklace N with k colours. Section 4.3 defines "
                        + "cut(N) as the least budget that bounds every row of a fair flipping sequence. "
                        + "Section 4.1 defines a flipping sequence by matching the beads of the two "
                        + "initial shares and exchanging each matched pair once.")),
                    Paragraph(Text(
                        "The proposition quantifies over naturals m and k and a surjective colour map "
                        + "from Fin (2m) to Fin k with every fibre even. A witness assigns a row to each "
                        + "of the m+1 times. Each row is an ordered bisection that splits every colour equally "
                        + "and has at most k+2 changes of share between consecutive positions of the open "
                        + "necklace. The final row exchanges the two initial shares. Each of the m steps "
                        + "exchanges two opposite-side beads of the same colour, and every bead changes "
                        + "side at exactly one step."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("necklace-exactly-once-cut-bound-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A six-colour counterexample"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take three consecutive copies of the block from Proposition 4.9, with disjoint "
                        + "colour pairs. The word a⁶b²a² c⁶d²c² e⁶f²e² uses six colours with multiplicities "
                        + "8, 2, 8, 2, 8, 2. The disputed bound is eight cuts on each of the sixteen rows "
                        + "of a fifteen-exchange sequence.")),
                    Paragraph(Text(
                        "Projection preserves fairness and complementation, and each exchange affects only "
                        + "its own block. Every fair local row has at least two internal cuts. The two-cut "
                        + "row is BBAAAAABBB up to swapping the shares. If a block stays within three cuts, "
                        + "its rows lie in the fourteen-row census of Figure 10 on p. 15. A complement-invariant "
                        + "score changes by ±2 at the unique rare-colour exchange, by at most one at the "
                        + "distinct change of bead 4, and by zero elsewhere. The total change must be zero, "
                        + "so each block visits at least four internal cuts.")),
                    Paragraph(Text(
                        "Under the eight-cut cap each such visit has internal counts 4, 2, 2 in some order "
                        + "and no cut at either join. Even cut counts and the uncut joins give all block "
                        + "endpoints a common side at that visit. Choose one visit from each block in time "
                        + "order. The first and last labels must differ, since identical two-cut rows "
                        + "would force the middle visiting block to stay fixed throughout that interval. "
                        + "If the middle label equals the first, the first visiting block must make all its "
                        + "changes between the middle and last visits. If it equals the last, the last "
                        + "visiting block must make all its changes between the first and middle visits. "
                        + "Either way the indicated block has only two cuts at its own visit, a contradiction.")),
                    Paragraph(Text(
                        "The second part of Question 4.11 asks for a uniform k+C bound with an absolute "
                        + "constant C. This counterexample forces C ≥ 3 for any such bound. The existence "
                        + "of such a constant remains unresolved by the refutation. Conjecture 4.13 in "
                        + "§4.7, p. 16 concerns a walk to the complementary bisection at budget k+1 and "
                        + "permits a bead to change sides repeatedly. Its separate endpoint is "
                        + "NecklaceFlipWalk.exists_fair_flip_walk."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alon-grabarz-grytczuk-wieclawska-2026-question-4-11"),
                    ResolutionKind.Refuted)))));
}
