using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class DescentRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rational spherical holonomy separates representatives of one fixed-axis Hopf ray.",
        H("Fixed-axis Hopf descent fails for the §39.13 holonomy"),
        Blocks(
            Describe.Lean(DescribeId.Create("edge"), DeclarationHandle.Create(Prefix + "edge"),
                H("Transport along one short edge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For unit endpoints a and b with b different from −a, compose the point reflection "
                    + "at a with the point reflection at their geodesic midpoint. The expression acts "
                    + "on any ambient quaternion q."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The fixed-axis descent claim"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The claim asks for a function of the Hopf image of every unit quaternion that recovers "
                    + "its Hopf image after closed transport. The three edges join 1, (3+4i)/5 and "
                    + "(3+4j)/5 in order and then return to 1. On each edge the transport is the "
                    + "composition of the point reflections at the initial point and the geodesic midpoint."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("The exact counterexample"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The input representatives 1 and i have the same Hopf image. Applying the three edge maps "
                    + "gives 1 and (15i+8j)/17. The output Hopf images are i and (161i+240j)/289. "
                    + "A function of the input Hopf "
                    + "image would have to give equal outputs, so no such function exists."))),
                DescribeRole.Theorem)),
        []));
}
