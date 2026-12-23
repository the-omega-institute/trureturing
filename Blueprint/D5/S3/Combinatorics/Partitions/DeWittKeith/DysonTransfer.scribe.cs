using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.DeWittKeith;

internal sealed class DysonTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.";
    private static readonly LibraryNoteRef DeWittKeith = LibraryNoteRef.Create("D5/L/ArithUnits/dewittkeith2025twosizes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "DysonTransfer for the rank-parity conjecture for partitions into two part sizes.",
        H("DysonTransfer"),
        Blocks(
            Describe.Lean(DescribeId.Create("valuation-swap"), DeclarationHandle.Create(Prefix + "valuationSwap"),
                H("Valuation swap"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith),
                Blocks(Paragraph(Text("The valuation swap exchanges the powers of two between size and multiplicity within each of the two rows of the OEOE class, transporting it injectively into EOEO. This formalizes the correspondence in the proof of Lemma 9."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("complement-cardinality"), DeclarationHandle.Create(Prefix + "twice_card_valuationSwapComplement"),
                H("Complement cardinality"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith),
                Blocks(Paragraph(Text("For odd M, twice the complement cardinality of the valuation swap in EOEO at weight 2M plus the number of divisors of M equals the sum of its divisors. The complement is indexed by positive divisor splits."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lemma-nine"), DeclarationHandle.Create(Prefix + "lemmaNine"),
                H("Lemma nine"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DeWittKeith),
                Blocks(Paragraph(Text("For odd M, twice the EOEO count at 2M plus the divisor count of M equals twice the OEOE count plus the divisor sum of M. This is Lemma 9, expressed without division."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyson-difference"), DeclarationHandle.Create(Prefix + "dyson_even_eq_rankTwo_even_add_divisor_difference"),
                H("Dyson difference"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith),
                Blocks(Paragraph(Text("For odd M the Dyson-even count at weight 2M equals the proposed-even count plus the divisor sum of M minus its divisor count, with the equality in the integers. This follows from the class counts and Lemma 9."))), DescribeRole.Theorem)
        )));
}
