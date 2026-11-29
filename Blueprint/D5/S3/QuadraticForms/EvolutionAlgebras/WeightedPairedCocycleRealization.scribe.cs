using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class WeightedPairedCocycleRealizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.";
    private const string Digest = "Terminal subdivision weights realize a normalized scalar cocycle.";

    private static DocumentBlock Statement(string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Realizing normalized cocycles by terminal subdivision weights"),
        Blocks(
            Paragraph(Text("Fix a field K, an arity m at least two, and a finite group Q. "
                + "Write n for m−1. Q may be nonabelian. The graph is the subdivided right Cayley digraph "
                + "with different path lengths for different labels, including the extra identity label. "
                + "Every support automorphism is a left translation.")),
            Paragraph(Text("This construction addresses the normalized weighted realization direction "
                + "of the rational-lift criterion in trureturing issue 35787, "
                + "https://github.com/the-omega-institute/trureturing/issues/35787#issuecomment-7257901856. "
                + "The broader questions on higher-arity evolution algebras appear in Question 43 of "
                + "the survey https://arxiv.org/html/2610.22248v1#Thmquestion43. "
                + "Elduque and Labra give the binary graph group-scheme sequence in Theorem 3.2 of "
                + "https://arxiv.org/html/1902.02191#S3.Thmtheorem2.")),
            Statement("Cocycle", "Normalized scalar cocycles",
                "The values are n-th roots of unity. Both identity arguments give one. The law is "
                + "c(q,r)c(qr,x) = c(r,x)c(q,rx).", DescribeRole.Definition),
            Statement("Extension", "The twisted group over a coefficient ring",
                "Given a coefficient map φ from K to S, the underlying pairs are (u,q) with u an n-th root "
                + "in S and q in Q. The product of (u,q) and (v,r) is (uvφ(c(q,r)),qr). "
                + "This formula uses the group product of Q in the displayed order.", DescribeRole.Definition),
            Paragraph(Text("The quotient projection sends (u,q) to q. Its kernel consists of the scalar "
                + "pairs (u,1), which are central by normalization of c. Over K the normalized rational "
                + "section sends q to (1,q) in these pair coordinates, or to (δ_q,1) in partition and "
                + "scalar coordinates, where δ_q is one at q and zero elsewhere.")),
            Paragraph(Text("In an abstract central extension of the constant group Q by μ_n, a normalized "
                + "rational section s chooses a K-point in each quotient fibre with s(1)=1. The element "
                + "s(q)s(r)s(qr)⁻¹ belongs to μ_n(K) and defines c(q,r). Associativity and centrality give "
                + "the cocycle law. The Lean construction takes that normalized cocycle as input.")),
            Statement("weight", "Support and terminal weights",
                "Use zero off support and one on every arrow except the final arrow of the path from x to xt. "
                + "That arrow has weight c(x,t), with t the group value of the label.", DescribeRole.Definition),
            Statement("unitWeights", "Unit weights on support",
                "Each supported weight is the value of a root of unity, so its image under any coefficient map "
                + "is a unit. Off support the coefficient is zero."),
            Statement("normalizedParameters", "The normalized left-translation lift",
                "Left translation by q has phase c(q,x) at core x and at each internal vertex on a path "
                + "starting at x. An ordinary arrow has equal phases at its endpoints. The final arrow "
                + "uses c(x,t)c(q,xt) = c(q,x)c(qx,t).", DescribeRole.Definition),
            Statement("normalizedParameters_root", "Normalization at the identity core",
                "The phase at core 1 is c(q,1), which is one."),
            Statement("pointParameters", "Lifts over arbitrary coefficient rings",
                "At every vertex of origin x the phase of (u,q) is uφ(c(q,x)). The scalar u can be "
                + "any n-th root in S. This definition also applies to nonreduced rings and the zero ring.",
                DescribeRole.Definition),
            Statement("pointParameters_root", "Recovering the scalar",
                "Evaluation at core 1 returns u."),
            Statement("groupAction", "Composition of weighted lifts",
                "Applying the lift of r and then the lift of q gives scalar multiplier φ(c(q,r)) "
                + "relative to the normalized lift of qr. Including the independent scalars gives "
                + "the full twisted multiplication of pairs.", DescribeRole.Definition),
            Statement("pointAction_natural", "Transport of the lifted action",
                "Applying a ring homomorphism to the output of the lift agrees with the transported "
                + "lift on the transported coordinate vector."),
            Statement("fieldMulEquiv", "Exhaustion of field automorphisms",
                "Classify the weighted paired automorphisms by their graph permutation and phase. The graph "
                + "permutation specifies q, and connectivity and the unit weights make the ratio to the "
                + "normalized lift constant. Its value at core 1 determines u.", DescribeRole.Definition),
            Statement("finiteFieldRealization", "Realization for every finite quotient",
                "Choose distinct natural numbers for the labels to construct the graph. The twisted group "
                + "is isomorphic to the full automorphism group of the resulting algebra over K.",
                DescribeRole.Definition),
            Paragraph(Text("For general commutative K-algebras, a point of the constant quotient is an "
                + "idempotent partition indexed by Q. On each nonzero corner the lift belonging to that "
                + "quotient element can be multiplied by an arbitrary scalar root of the corner. The "
                + "companion ring-points construction assembles these actions, proves the natural "
                + "group-valued isomorphism, and identifies the representing algebra. Yoneda then "
                + "identifies the corresponding affine group scheme.")),
            Paragraph(Text("The scalar kernel μ_n can be nonsplit or nonreduced. A quotient fibre of "
                + "Kummer form z^n=b with b outside (K×)^n has no K-point, so an extension with such "
                + "a fibre admits no rational section of the required kind.")))));
}
