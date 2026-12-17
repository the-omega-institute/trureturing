using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class SerradillaMerineroTriOrdinarizationStabilityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability";
    private const string Digest = "Stabilization of tri-ordinarization depth counts from genus 6j + 18.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/serradillamerinero2026beyondquasiordinarization");
    private static readonly LibraryNoteRef ParitySource =
        LibraryNoteRef.Create("D5/L/Semigroups/brasamoros2012ordinarization");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Stabilization of tri-ordinarization depth counts"),
        Blocks(
            Describe.Lean(DescribeId.Create("tri-ordinarization-count"),
                DeclarationHandle.Create(Gid + ".t3Count"), H("The count at genus g and depth r"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A numerical semigroup is an additive submonoid of the nonnegative integers "
                    + "with finitely many gaps. Genus g means exactly g gaps. The multiplicity m is the least "
                    + "positive member. Section 6 requires m ≤ g − 2 and counts the positive members at most g − 2 "
                    + "to obtain depth r. The swap that removes m and inserts the third-largest gap must be closed "
                    + "under addition. It retains zero and has finite complement. Each genus-g semigroup contains "
                    + "every integer at least 2g, so membership below 2g determines it."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("tri-ordinarization-stabilizes"),
                DeclarationHandle.Create(Gid + ".t3Count_stabilizes"),
                H("The counts stabilize for every fixed depth deficit"),
                StatementSource.FromAuthor(F.Disp(TheoremStatement())), AssessedProvenance.FromRepo(Source, ParitySource),
                Blocks(Paragraph(Text("This answers the eventual stabilization clause of Question 8.1. "
                        + "The reference genus is 6j + 18, where the depth is 2j + 7. All compared depths are positive.")),
                    Paragraph(Text("High ordinarization forces even membership up to genus g, as in the parity argument "
                        + "of Bras-Amorós. There is an even tail starting at 4(j + 1), and the three largest gaps are odd "
                        + "and above the start of that tail. Shift the odd members up by two and fix the even members. "
                        + "The inverse shifts the odd members down by two. The move adds one gap overall, preserves "
                        + "multiplicity, and raises the three largest gaps by two.")),
                    Paragraph(Text("The even tail puts twice the third-largest gap in the swap. Differences between "
                        + "the largest gaps remain the same even integers, so the closure test for the swap is invariant. "
                        + "Depth increases by one when g is odd and stays fixed when g is even. Induction on the resulting "
                        + "bijections at adjacent genera compares every admissible genus with 6j + 18."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("serradilla-merinero-2026-tri-ordinarization-stabilization"),
                    ResolutionKind.Proved)))));

    private static Formula TheoremStatement()
    {
        var g = Id("g");
        var j = Id("j");
        var threshold = Add(Multiply(Num(6), j), Num(18));
        var naturals = F.Seq(F.Mathbb, F.Grp(Id("N")));
        var guard = new Formula.Relation(threshold, FormulaRelationOperator.LessThanOrEqual, g);
        return new Formula.BindMany(FormulaQuantifier.ForAll,
            [new(FormulaIdentifier.Create("j"), naturals), new(FormulaIdentifier.Create("g"), naturals)],
            new Formula.Logic(guard, FormulaLogicOperator.Implies,
                Equal(Call("t3Count", g, Depth(g, j)), Call("t3Count", threshold, Depth(threshold, j)))));
    }

    private static Formula Depth(Formula genus, Formula deficit) =>
        Subtract(Subtract(new Formula.Floor(new Formula.Fraction(genus, Num(2))), Num(2)), deficit);
}
