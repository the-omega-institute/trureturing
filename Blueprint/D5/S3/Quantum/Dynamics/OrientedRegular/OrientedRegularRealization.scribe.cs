using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.OrientedRegular;

internal sealed class OrientedRegularRealizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A signed equitable lift with independent marked vertices can be completed to a connected regular oriented graph.",
        H("Regular signed lifts with cancelling attachments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-regular-lift"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularRealization.regularLift"),
                H("A lift with singleton marked cells"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a finite signed skew adjacency A with connected support and a nonempty independent set M of common positive degree δ. Choose an even integer r ≥ 2 with every original degree at most δr. Use singleton cells at M and cells with r² elements elsewhere. Connect singleton cells to their neighboring cells by complete blocks. Two large cells are connected by matching their first coordinates.")),
                    Paragraph(Text("The target degree is D = δr². In each large cell, partition the vertices into pairs with equal rows of the normalized inclusion Q. For each unit of a pair's common degree deficit, attach a fresh gadget by arcs x → z → y at the two old endpoints. The gadget has D + 2 vertices and omits a three-edge star centered at z and a matching outside that star. Its center gains two edges and finishes at degree D.")),
                    Paragraph(Text("The inclusion assigns zero rows to the gadgets. The two contributions at each gadget center cancel because the paired rows agree. The completed connected signed adjacency G satisfies Q†Q = I and GQ = Q(rA). Each marked row and marked column is a coordinate indicator."))),
                DescribeRole.Theorem)),
        []));
}
