using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9TransverseOverlapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseOverlap";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The transverse parity pairing constrains the shared banks of two colours.",
        H("Orthogonality on the overlap of two bank supports"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-transverse-no-single-mixed"),
                DeclarationHandle.Create(Module + ".no_single_mixed"),
                H("Two balanced cubic colours cannot share exactly one chosen bank"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The Huang eigenspace over the three-element field is self-dual for the parity pairing. Choose one eigenvector of each colour with a nonzero value at a shared bank. Their pairing sums only over the intersection of the two supports.")),
                    Paragraph(Text("If the intersection has just one bank, its two coefficients and its parity sign are nonzero, contradicting orthogonality. This excludes the one-mixed-bank cases of the five-free-axis branch of Problem 2, independently of the number of empty banks. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-transverse-pair-proportional"),
                DeclarationHandle.Create(Module + ".proportional_of_inter_pair"),
                H("Two shared banks force a fixed nonzero coordinate ratio"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Hold a witness of the second colour fixed at one shared bank. Pairing it with a witness of the first colour at the same bank shows that the second coefficient is also nonzero. Pairing it with an arbitrary witness of the first colour then gives the same coordinate ratio for every witness.")),
                    Paragraph(Text("When the two shared banks have equal transverse parity, their common twist cancels. Each colour then occupies exactly the same free words in the two banks."))),
                DescribeRole.Theorem)),
        []));
}
