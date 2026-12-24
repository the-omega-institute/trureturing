using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Symplectic;

internal sealed class ProjectiveQuarticFlowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized characteristic trajectories of a coupled homogeneous quartic satisfy a quantitative slope descent and transverse vanishing estimate.",
        H("Projective quartic Hamiltonian flow"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("projective-flow-lyapunov"),
                DeclarationHandle.Create("D5/S3/Geometry/Symplectic/ProjectiveQuarticFlow.projective_flow_lyapunov"),
                H("Projective flow and integrated transverse Lyapunov estimate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Quotient differentiation of the actual Hamiltonian gives all normalized chart equations on the zero characteristic level.")),
                    Paragraph(Text("A strictly negative mixed quadratic bound and a nonpositive transverse quartic make the slope strictly decreasing precisely when the transverse pair is nonzero.")),
                    Paragraph(Text("The cumulative squared transverse amplitude is bounded by the slope drop. A lower slope bound and a bounded derivative of the squared amplitude imply its forward limit is zero."))),
                DescribeRole.Theorem)
        ), []));
}
