using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics;

internal sealed class UniformRelativeRetentionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local progress and a contracting defect give one explicit positive relative lower bound for every natural horizon.",
        H("Uniform relative retention"), Blocks(
            Paragraph(Text("Let 0<a<=1, 0<h<=1, 0<=q<1, tau<=1 and K>=0. "
                + "Choose a real m and a natural M with 1<M*m. This inequality already implies m>0. "
                + "Set C=a^(M+1)*h*exp(-K*sqrt(1-tau)/(a*(1-sqrt(q)))). "
                + "The same C works for all admissible real sequences H and t.")),
            Describe.Lean(DescribeId.Create("uniform-relative-retention"),
                DeclarationHandle.Create("D5/S1/Dynamics/UniformRelativeRetention.uniform_relative_retention"),
                H("An explicit coefficient independent of the entrance time"),
                StatementSource.FromLean(), AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Assume 0<H(0)<=1 and a*H(n)<=H(n+1)<=H(n). "
                        + "Only inside H(n)<=h is the progress variable required to be nonnegative. "
                        + "In that region, t increases by at least m while t<tau. Once t>=tau, "
                        + "the defect satisfies 1-t(n+1)<=q*(1-t(n)), and the relative height loss "
                        + "is at most K*sqrt(1-t(n)). The conclusion is 0<C<=1 and C*H(0)<=H(n) "
                        + "at every natural n.")),
                    Paragraph(Text("Positivity of every H(n) follows from the one-step lower bound. "
                        + "In the small-height region, avoiding t>=tau for M steps would give "
                        + "t(M)>=M*m>1>=tau. Thus the contracting region is reached within M steps. "
                        + "The sum of square-root defects after entry is bounded by "
                        + "sqrt(1-tau)/(1-sqrt(q)). Applying the discrete Gronwall inequality to "
                        + "the reciprocal heights gives the exponential factor in C. "
                        + "The preceding at most M steps contribute the factor a^M.")),
                    Paragraph(Text("The first entrance into H<=h may occur arbitrarily late. "
                        + "If it occurs after time zero, the preceding height exceeds h and the next "
                        + "height is at least a*h. Since H(0)<=1, this transfers the local estimate "
                        + "with the additional relative factor a*h. If the initial height is already "
                        + "small, the local estimate is stronger; before any entrance the height "
                        + "itself supplies the claimed bound.")),
                    Paragraph(Text("No global upper bound on t is assumed. The standard real square root "
                        + "is zero on negative arguments, so overshoots beyond one remain in scope. "
                        + "The boundary cases q=0, tau=1 and a=1 are included. "
                        + "Applications to matrix iterations must separately establish these scalar "
                        + "hypotheses for their actual state trajectories."))),
                DescribeRole.Theorem))));
}
