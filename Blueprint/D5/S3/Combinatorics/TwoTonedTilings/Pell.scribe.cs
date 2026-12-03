using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoTonedTilings;

internal sealed class TwoTonedPellDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/TwoTonedTilings/Pell.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/davissimay2020twotonedtilings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bijection for the corrected Pell tiling identity.",
        H("A bijection for the shifted Pell sum"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-toned-pell-bijection"),
                DeclarationHandle.Create(Owner + "tilingPellEquiv"),
                H("The length-preserving correspondence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For each natural n the domain is the disjoint union indexed by "
                        + "0 ≤ i ≤ ⌊n/4⌋. Its i-th fiber consists of two-toned boards of length n+1 "
                        + "with 2i+1 red squares and 2i terminal white tiles. The target consists of "
                        + "length-n boards with two colors of monomer and one kind of domino.")),
                    Paragraph(Text("Strip the terminal white tiles, saving their excess lengths, and "
                        + "split the remaining board at its red squares. Mark each white tile end with "
                        + "the first monomer color. The first two resulting gaps encode two binary "
                        + "segments with an intervening domino if both gaps are nonempty, or one "
                        + "binary segment with a free tail that distinguishes the other cases.")),
                    Paragraph(Text("The remaining 2i gaps each contribute a domino followed by their "
                        + "end-marked word and the free tail from the corresponding terminal tile. "
                        + "The domino count recovers i by division by two. Its parity recovers the "
                        + "initial case, and splitting at dominoes recovers the ordered blocks. "
                        + "Reading monomer colors recovers the original white tiles and their excesses."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-toned-pell-identity"),
                DeclarationHandle.Create(Owner + "tilingSum_eq_pell_succ"),
                H("The tiling sum"), StatementSource.FromAuthor(PellFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The sum S(n) adds the fiber cardinalities over precisely "
                        + "0 ≤ i ≤ ⌊n/4⌋. The summand is a(2i, 2i+1, n−4i) in the notation "
                        + "where the terminal-white requirement is the first argument.")),
                    Paragraph(Text("Splitting a Pell word at its first tile gives the Pell recurrence "
                        + "with initial board counts one and two. Thus the count is P(n+1) with "
                        + "P(0)=0 and P(1)=1. Both editions print P(n), which already fails for the "
                        + "one-red-square board at n=0. The shifted arithmetic is known from the "
                        + "source generating function. The correspondence above provides the "
                        + "combinatorial proof invited by the authors."))),
                DescribeRole.Theorem))));

    private static Formula PellFormula()
    {
        var n = F.Id("n");
        var next = new Formula.Binary(n, FormulaBinaryOperator.Add, D(1));
        return Disp(new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"),
            Seq(Mathbb, Grp(F.Id("N"))),
            Equal(new Formula.Apply(F.Id("S"), [n]), new Formula.Apply(F.Id("P"), [next]))));
    }
}
