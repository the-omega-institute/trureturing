using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.DeWittKeith;

internal sealed class EvenRankDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.";
    private static readonly LibraryNoteRef DeWittKeith = LibraryNoteRef.Create("D5/L/ArithUnits/dewittkeith2025twosizes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "EvenRank for the rank-parity conjecture for partitions into two part sizes.",
        H("EvenRank"),
        Blocks(
            Describe.Lean(DescribeId.Create("even-class-count"), DeclarationHandle.Create(Prefix + "rankTwo_even_count_by_classes"),
                H("Even class count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith),
                Blocks(Paragraph(Text("At N congruent to 2 modulo 4, the proposed-even count is twice the sum of the OEOE count and the OEEO subclass in which the second product is 2 modulo 4. The class correspondence uses DeWitt–Keith Lemmas 1–3 and Table 1."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("size-doubling"), DeclarationHandle.Create(Prefix + "sizeDoublingEquiv"),
                H("Size doubling"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith),
                Blocks(Paragraph(Text("The OEOE class is bijective to the disjoint union of the distinguished EOOE and OEEO subclasses by doubling the size in the row with product 2 modulo four and halving its multiplicity. The inverse excludes equal sizes. This realizes the doubling argument of Lemma 6."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("even-count"), DeclarationHandle.Create(Prefix + "rankTwo_even_count"),
                H("Even count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith),
                Blocks(Paragraph(Text("At every N congruent to 2 modulo four, the proposed-even count equals twice the all-odd swap-domain count plus four times the distinguished OEEO subclass count."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("even-congruence"), DeclarationHandle.Create(Prefix + "rankTwo_even_mod_four"),
                H("Even congruence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith),
                Blocks(Paragraph(Text("For every n in the naturals and every one of the five progressions the proposed-even rank count is divisible by four."))), DescribeRole.Theorem)
        )));
}
