using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.DeWittKeith;

internal sealed class ConjectureOneDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.";
    private static readonly LibraryNoteRef DeWittKeith = LibraryNoteRef.Create("D5/L/ArithUnits/dewittkeith2025twosizes");
    private static readonly LibraryNoteRef Keith = LibraryNoteRef.Create("D5/L/ArithUnits/keith2016smallnumber");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "ConjectureOne for the rank-parity conjecture for partitions into two part sizes.",
        H("ConjectureOne"),
        Blocks(
            Describe.Lean(DescribeId.Create("total-congruences"), DeclarationHandle.Create(Prefix + "total_mod_four"),
                H("Total congruences"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Keith),
                Blocks(Paragraph(Text("On each of the five progressions and every natural n the number of two-size partitions is divisible by four. Keith Theorem 1 gives the four progressions other than 16n+14 and Theorem 5 gives 16n+14. Here the residue obstructions and the exact doubling of positive norm representations supply a combinatorial proof."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("conjecture-one"), DeclarationHandle.Create(Prefix + "conjectureOne"),
                H("Conjecture one"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith, Keith),
                Blocks(Paragraph(Text("For every n at least zero, the counts in each of the two parity classes of the proposed rank are divisible by four on 16n+14, 36n+30, 72n+42, 196n+70 and 252n+114. The same conclusion holds for Dyson’s rank on 36n+30, 72n+42, 196n+70 and 252n+114. Lemma 9 gives the EOEO–OEOE class difference. Conjugation turns twice that difference into the Dyson-even count minus the proposed-even count. Subtracting each even count from the unrefined total gives the corresponding odd count. The separate residue-zero observation following the numbered conjecture is outside this result."))), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("dewitt-keith-rank-parity-conjecture-one"), ResolutionKind.Proved))
        )));
}
