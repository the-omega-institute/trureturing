using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DistanceMagic;

internal sealed class BatalGeneratingMagicRefutationDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/batal2026generatingmagic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A twelve-vertex distance magic graph refutes Batal's Conjecture 4.4.",
        H("Generating magic maps on distance magic graphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("batal-conjecture-4-4"),
                DeclarationHandle.Create(Module + ".claim"), H("Conjecture 4.4"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "The conjecture ranges over all finite simple graphs with an ordinary "
                        + "distance magic labeling. Such a labeling bijects the vertices with "
                        + "the integers from 1 to the graph order and has constant integer "
                        + "sums over open neighborhoods.")),
                    Paragraph(Text(
                        "For every finite abelian group of the same order, the conjecture asks "
                        + "for a map with constant group-valued open-neighborhood sums whose "
                        + "image generates the group. The map may use zero and repeat labels."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("batal-conjecture-4-4-refutation"),
                DeclarationHandle.Create(Module + ".result"), H("A twelve-vertex counterexample"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Label vertex i by i. The twelve open-neighborhood sums are all 25. "
                        + "Use the group ℤ/2ℤ × ℤ/2ℤ × ℤ/3ℤ of order 12.")),
                    Paragraph(Text(
                        "Over the binary field the adjacency matrix has a checked left inverse "
                        + "and sends the parity vector of the ordinary labels to the all-ones "
                        + "vector. In each binary coordinate of a magic map, the left inverse "
                        + "forces the label vector to be the corresponding coordinate of the "
                        + "magic constant times the parity vector.")),
                    Paragraph(Text(
                        "The projected labels are zero on even vertices and equal to the "
                        + "projected magic constant on odd vertices. They lie in a subgroup "
                        + "of order at most two in the order-four quotient. A surjective group "
                        + "projection sends a generating set to a generating set, so the "
                        + "original labels cannot generate the order-twelve group. Lean "
                        + "certifies the obstruction using a nonzero binary functional that "
                        + "annihilates the projected constant and all projected labels."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("batal-2026-generating-distance-magic"),
                    ResolutionKind.Refuted)))));
}
