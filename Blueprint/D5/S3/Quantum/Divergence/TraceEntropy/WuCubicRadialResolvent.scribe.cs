using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.TraceEntropy;

internal sealed class WuCubicRadialResolventDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Divergence/TraceEntropy/WuCubicRadialResolvent.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    private static DocumentBlock.Describe Result(string id, string declaration, string title, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(body))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite complex matrix estimates for the radial cubic entropy resolvent.",
        H("Radial cubic entropy resolvent"), Blocks(
            Paragraph(Text("Use complex square matrices on an arbitrary finite index type, the ordinary "
                + "trace, the Frobenius norm, and the L2 operator norm. For a positive definite A and "
                + "a Hermitian direction Y, the physical radial path is N=A+uY. At t ≥ 0 put P=A+tI "
                + "and R=P⁻¹. The estimates below supply finite-matrix steps of the cubic entropy "
                + "radial argument in companion theory §29, based on Wu v1, equation (3.54).")),
            new DocumentBlock.Section(H("Absorption and product estimates"), Blocks(
                Result("weight-absorption", "resolvent_weight_absorption", "Absorption of the resolvent weight",
                    "Let A and W be Hermitian and suppose −εA ≤ tW ≤ εA in Loewner order, for real "
                    + "t and ε. Then t²‖W²‖²_F ≤ ε²‖AW‖²_F. Diagonalize W, writing its real eigenvalues "
                    + "as wᵢ and the transformed A as B. The diagonal inequalities imply |twᵢ| ≤ ε Re Bᵢᵢ, "
                    + "and (Re Bᵢᵢ)² ≤ Re(B²)ᵢᵢ by the squared column norm. Multiplying by wᵢ² and "
                    + "summing gives the stated bound, including indefinite W."),
                Result("product-bounds", "resolvent_product_bounds", "Two dimension-free product bounds",
                    "Under the same Hermitian and Loewner hypotheses, assume t ≥ 0, ε ≥ 0 and "
                    + "‖W‖_op ≤ ε. Then both ‖(A+tI)W²‖_F and ‖W(A+tI)W‖_F are at most "
                    + "2ε‖AW‖_F. The absorption bound controls t‖W²‖_F. The mixed Frobenius and "
                    + "operator norm inequality bounds AW² and WAW by ε‖AW‖_F individually. "
                    + "Adding the two contributions proves each estimate."))),
            new DocumentBlock.Section(H("Radial variation"), Blocks(
                Result("cube-variation", "radial_cube_variation", "Exact ordered cubic variation",
                    "Let A,Y,S,T be arbitrary finite complex square matrices, t,u real, with ST=TS=I "
                    + "and T²=A+tI. Put N=A+uY, P=A+tI and W=SYS. The conjugated variation "
                    + "S(N²Y+NYN+YN²)S equals A²W+AWA+WA² + "
                    + "u[2(AWPW+WPWA)+2WPAW] + 3u²WPWPW. "
                    + "The inverse relations imply that S and T commute with A, so SNT=A+uWP "
                    + "and TNS=A+uPW. Expanding these ordered products gives the identity. "
                    + "For the resolvent one takes S=R^(1/2) and T=P^(1/2)."),
                Result("radial-entropy-derivative", "hasDerivAt_radial_trace_entropy", "Derivative of the unnormalized cubic entropy",
                    "For Hermitian A,Y and a real u with N=A+uY positive definite, set "
                    + "M(v)=A+vY and V=N²Y+NYN+YN². The real function "
                    + "Re Tr(M(v)³ log M(v)³ − M(v)³ log A³) − Re Tr(M(v)³) + Re Tr(A³) "
                    + "has derivative 3 Re Tr(V(log N−log A)) at u, using real spectral functional "
                    + "calculus for the logarithms. A positive definite A gives the unnormalized relative "
                    + "entropy of the cubes. The cube derivative comes from the product rule. The identity "
                    + "term in the trace-entropy derivative cancels the derivative of the mass term, "
                    + "and the logarithm of a Hermitian cube is three times the logarithm of its base."))),
            new DocumentBlock.Section(H("Base resolvent coefficient"), Blocks(
                Result("trace-resolvent-coefficient", "radial_trace_resolvent_coefficient", "Spectral trace coefficient",
                    "For positive definite A and Hermitian Y, choose an orthonormal eigenbasis of A. "
                    + "Write aᵢ for its positive eigenvalues and Z for Y in this basis. At every real t ≥ 0, "
                    + "the real trace Re Tr((A²Y+AYA+YA²)RYR) equals the sum over i,j of "
                    + "(aᵢ²+aᵢaⱼ+aⱼ²)|Zᵢⱼ|²/((aᵢ+t)(aⱼ+t)). The trace is invariant under the "
                    + "basis change, and Hermitian symmetry gives ZᵢⱼZⱼᵢ=|Zᵢⱼ|²."),
                Result("integrated-coefficient", "integral_radial_trace_resolvent_coefficient", "Integrated logarithmic divided difference",
                    "For positive definite A and Hermitian Y the same real trace, regarded as a "
                    + "function of t on (0,∞), is integrable. Its integral is the sum over i,j of "
                    + "(aᵢ²+aᵢaⱼ+aⱼ²)L(aᵢ,aⱼ)|Zᵢⱼ|², with L(a,b)=(log a−log b)/(a−b) "
                    + "for a≠b and L(a,a)=1/a. Each reciprocal pair is integrable, and evaluating "
                    + "its integral before summing gives precisely this coefficient P_A(Y)."))),
            Paragraph(Text("These finite results supply the absorption estimate, mixed products, ordered "
                + "variation, entropy derivative and leading integrated coefficient of the radial argument. "
                + "Bounding the full pointwise remainder and integrating the perturbed path are further "
                + "mathematical obligations for the uniform neighborhood inequality.")))));
}
