using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.DeWittKeith;

internal sealed class PartitionPairingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.";
    private static readonly LibraryNoteRef DeWittKeith = LibraryNoteRef.Create("D5/L/ArithUnits/dewittkeith2025twosizes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "PartitionPairing for the rank-parity conjecture for partitions into two part sizes.",
        H("PartitionPairing"),
        Blocks(
            Describe.Lean(DescribeId.Create("partition"), DeclarationHandle.Create(Prefix + "Partition"),
                H("Partition"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DeWittKeith),
                Blocks(Paragraph(Text("A two-size partition has natural part sizes a > b > 0 and positive multiplicities m and k. Its weight is am+bk. Each such tuple is the decreasing-size representation used in Section 2."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("dyson-rank"), DeclarationHandle.Create(Prefix + "dyson"),
                H("Dyson rank"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DeWittKeith),
                Blocks(Paragraph(Text("The Dyson rank is the integer a-m-k."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("proposed-rank"), DeclarationHandle.Create(Prefix + "rankTwo"),
                H("Proposed rank"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DeWittKeith),
                Blocks(Paragraph(Text("The proposed rank is the integer a+b-2m-k."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("conjugation"), DeclarationHandle.Create(Prefix + "conjugate_involutive"),
                H("Conjugation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DeWittKeith),
                Blocks(Paragraph(Text("Ferrers conjugation sends (a,b,m,k) to (m+k,m,b,a-b), preserves weight and is involutive. It gives the parity-class correspondence of Lemmas 1–3."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("even-classes"), DeclarationHandle.Create(Prefix + "even_rank_classes"),
                H("Even classes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DeWittKeith),
                Blocks(Paragraph(Text("For weights N congruent to 2 modulo 4 the proposed-even types are EOEE, OEOE, OEEO and the Dyson-even types are EEOE, EOEO, OEEO. The letters are ordered a,m,b,k. Table 1 lists the nonempty parity classes and their conjugation partners. Applying the rank formulas in Section 5 to those classes gives this classification."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("factor-pairs"), DeclarationHandle.Create(Prefix + "twice_card_mod_four"),
                H("Factor pairs"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith),
                Blocks(Paragraph(Text("For odd M with 2M not a sum of two squares, twice the count of all-odd tuples of weight 2M with distinct multiplicities and multiplicity sum 2 modulo 4 is congruent modulo 4 to the divisor count of M when M is 1 modulo 4, and to zero otherwise. The reordered size–multiplicity swap has crossed fixed points indexed by unequal factor pairs. This extends the argument around Lemmas 7 and 8."))), DescribeRole.Theorem)
        )));
}
