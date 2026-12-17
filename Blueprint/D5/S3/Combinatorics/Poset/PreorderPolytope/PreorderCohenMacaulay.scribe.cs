using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.PreorderPolytope;

internal sealed class PreorderCohenMacaulayDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderCohenMacaulay";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/athanasiadischapoton2026preorders");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Prove Cohen–Macaulayness of preorder lattice-point posets.",
            "symbolic-finite-preorder-proof"),
        H("Cohen–Macaulayness of preorder lattice-point posets"),
        Blocks(
            Describe.Lean(DescribeId.Create("preorder-cohen-macaulay-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The Cohen–Macaulay assertion in Question 4.6"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Take a nonempty finite preordered set. Its lattice points are the "
                        + "nonnegative integer vectors whose sum on each lower ideal is at "
                        + "most the cardinality of that ideal. Order the points coordinatewise. "
                        + "In the link of each chain, including the empty chain, every augmented "
                        + "cycle below the top dimension is a boundary over the integers and "
                        + "every field."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("preorder-cohen-macaulay-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Vanishing of reduced homology in every link"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Restrict the shelling to facets that contain the chosen chain. "
                        + "Deleting the chain from those facets gives a pure shelling of its link.")),
                    Paragraph(Text(
                        "The new faces at each step contain the restriction face inside the "
                        + "current facet. If a cycle has a nonzero coefficient on a new face "
                        + "below top dimension, there is a vertex of the current facet outside "
                        + "the restriction face. Inserting that vertex with the incidence sign "
                        + "fills the cycle on the new faces. Subtracting this boundary leaves "
                        + "a cycle supported on earlier facets.")),
                    Paragraph(Text(
                        "The incidence sign counts the vertices that precede the deleted vertex "
                        + "in its chain. This is the sign used by the augmented simplicial boundary."))),
                DescribeRole.Theorem))));
}
