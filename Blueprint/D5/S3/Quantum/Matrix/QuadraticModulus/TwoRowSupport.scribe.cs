using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class TwoRowSupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Matrix/QuadraticModulus/TwoRowSupport";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The explicit two-row Gram radical bounds and attains a real Hilbert-space support value.",
        H("An evaluated two-row support value"),
        Blocks(
            Paragraph(Text("For real a,b,c put l=(a+c+sqrt((a-c)^2+4b^2))/2. "
                + "This is an explicit characteristic root, not a definition by "
                + "a supremum. For vectors r,t in a real inner product space, "
                + "put M(r,t)=sqrt(l(norm(r)^2,inner(r,t),norm(t)^2)).")),
            Entry("largerRoot_properties", "Characteristic root and boundary pivots",
                "For all real a,b,c, a<=l, c<=l and (l-a)(l-c)=b^2. "
                + "No positive-semidefinite assumption is needed for these scalar "
                + "identities. Zero off-diagonal entries and repeated roots are included."),
            Entry("quadratic_le_largerRoot", "The full quadratic bound",
                "For all real a,b,c,s,t, a s^2+2b s t+c t^2 "
                + "is at most l(a,b,c)(s^2+t^2). At the zero pivot l=a, "
                + "the characteristic identity forces b=0. At a positive pivot, "
                + "multiplication by l-a gives an exact nonnegative square."),
            Entry("exists_unit_top_vector", "An explicit attaining output direction",
                "For all real a,b,c there are real s,t with s^2+t^2=1, "
                + "a s+b t=l s and b s+c t=l t. If b is nonzero, normalize "
                + "(b,l-a). If b=0, use a coordinate direction with the larger "
                + "diagonal value. The repeated-root case needs no unique direction."),
            Entry("supportRadius_nonneg", "Nonnegative support radius",
                "For every real inner product space and vectors r,t, M(r,t)>=0."),
            Entry("unit_pair_bound", "Two observations on a unit input",
                "For every real inner product space, all vectors r,t,x and "
                + "norm(x)=1, sqrt(inner(r,x)^2+inner(t,x)^2)<=M(r,t). "
                + "Cauchy-Schwarz is applied to the SAME input x and the "
                + "combination inner(r,x)r+inner(t,x)t. The two rows are not "
                + "optimized independently."),
            Entry("exists_unit_pair_attainer", "An actual attaining input",
                "For every real inner product space and r,t,x0 with norm(x0)=1, "
                + "there exists x with norm(x)=1 and "
                + "sqrt(inner(r,x)^2+inner(t,x)^2)=M(r,t). For positive M, "
                + "a unit top output direction (s,v) gives x=(s r+v t)/M. "
                + "The characteristic equations prove both "
                + "normalization and the exact two observations. For M=0 the "
                + "given feasible x0 is used directly; no inverse is taken."))));

    private static DocumentBlock Entry(string name, string title, string text) =>
        Describe.Lean(DescribeId.Create("quadratic-two-row-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}
