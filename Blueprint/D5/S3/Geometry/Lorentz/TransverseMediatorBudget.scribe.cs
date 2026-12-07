using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class TransverseMediatorBudgetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive directional margins give a common budget for transverse derivative couplings.",
        H("A finite transverse mediator cone budget"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-cone-budget"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/TransverseMediatorBudget.sharp_cone_budget"),
                H("An exact directional bound and its inertia comparison"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take finitely many positive directional margins and real couplings. The directional energy quadratic is nonnegative for all real wave and mediator velocities exactly when the sum of the coupling squares divided by their margins is at most the wave margin.")),
                    Paragraph(Text("For the necessity of the bound, take wave velocity one and each mediator velocity equal to its coupling divided by its margin. For sufficiency, the same shifted velocities give a sum of squares.")),
                    Paragraph(Text("A second family of positive denominators represents the squared masses. If the cone budget holds and each directional margin is at most a common nonnegative efficiency times its squared mass, the sum of the coupling squares divided by the squared masses is at most that efficiency times the wave margin. The field equations, flux and characteristic calculation belong to the companion linear model."))),
                DescribeRole.Theorem)
        ), []));
}
