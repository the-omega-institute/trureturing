using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.DeWittKeith;

internal sealed class ProgressionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.";
    private static readonly LibraryNoteRef DeWittKeith = LibraryNoteRef.Create("D5/L/ArithUnits/dewittkeith2025twosizes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Progressions for the rank-parity conjecture for partitions into two part sizes.",
        H("Progressions"),
        Blocks(
            Describe.Lean(DescribeId.Create("progressions"), DeclarationHandle.Create(Prefix + "Progression"),
                H("Progressions"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DeWittKeith),
                Blocks(Paragraph(Text("The five cases correspond respectively to (16,14), (36,30), (72,42), (196,70), (252,114). The progression parameter is an arbitrary natural number."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weight"), DeclarationHandle.Create(Prefix + "weight"),
                H("Weight"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DeWittKeith),
                Blocks(Paragraph(Text("The five weight functions are 16n+14, 36n+30, 72n+42, 196n+70 and 252n+114."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("rank-count"), DeclarationHandle.Create(Prefix + "rankCount"),
                H("Rank count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DeWittKeith),
                Blocks(Paragraph(Text("For any integer-valued rank, rankCount counts the weight-N tuples with integer remainder modulo two equal to the chosen element of Fin 2."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "ConjectureOne"),
                H("Claim"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DeWittKeith),
                Blocks(Paragraph(Text("For every natural n, every progression p and every residue r in Fin 2, the proposed-rank count is zero modulo four. The Dyson-rank count is zero modulo four for the four progressions other than 16n+14. This is exactly the numbered Conjecture 1, Section 5, page 8."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("divisor-congruences"), DeclarationHandle.Create(Prefix + "divisor_congruences"),
                H("Divisor congruences"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith),
                Blocks(Paragraph(Text("For the four progressions other than 16n+14 the divisor count and sum of positive divisors of the half-weight are both divisible by four. The half-weight is pq with p equal to 3 or 7, prime to q, and q nonsquare."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("swap-contribution"), DeclarationHandle.Create(Prefix + "swapContribution_mod_four"),
                H("Swap contribution"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith),
                Blocks(Paragraph(Text("The all-odd exchange contribution is divisible by four on all five progressions. In the first case M is 3 modulo four, and otherwise the divisor congruence supplies the result."))), DescribeRole.Theorem)
        )));
}
