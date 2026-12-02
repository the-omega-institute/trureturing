using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class WeightedPairedCocycleRingPointsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.";
    private const string Digest = "Idempotent corners preserve the cocycle lifts over commutative algebras.";

    private static DocumentBlock Statement(string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Cocycle lifts over commutative coefficient rings"),
        Blocks(
            Paragraph(Text("For the weighted paired algebra of a normalized cocycle, use the complete "
                + "orthogonal decomposition indexed by row-to-column permutations of the two tagged "
                + "vertex copies. On every nonzero component, normalized descent gives a field "
                + "lift and an arbitrary scalar root in the corner ring.")),
            Statement("row", "The row permutation of a quotient element",
                "The inverse of the paired left translation gives the row-to-column permutation.",
                DescribeRole.Definition),
            Statement("corner_lift", "The unique quotient label and corner root",
                "The graph permutation is one left translation. The normalized phases of that translation "
                + "are identified by their value at core 1 and propagation along the connected support. "
                + "The scalar multiplier lies in the roots of unity of the corner ring."),
            Statement("CornerPoints", "Data over a coefficient algebra",
                "A complete idempotent partition is accompanied by its quotient label and a scalar root "
                + "on each nonzero corner. Zero corners carry no choices.", DescribeRole.Definition),
            Statement("assemble", "Joint reconstruction",
                "On each nonzero corner assemble the normalized lift with its specified scalar. "
                + "The complete partition reconstructs an actual product-preserving invertible map.",
                DescribeRole.Definition),
            Statement("cornerPointsEquiv", "All automorphisms over each coefficient ring",
                "Assembly is surjective by normalized descent. For injectivity recover the partition by "
                + "the permutation idempotents, the label by the row permutation, and the scalar "
                + "by the action at the translated identity core. The result includes the zero ring "
                + "and nonreduced coefficient rings.", DescribeRole.Definition),
            Statement("pointsEquiv", "Quotient partition and scalar coordinates",
                "Restrict the partition to row permutations of quotient elements. The product of the "
                + "corner rings is the coefficient ring, so the independent corner roots assemble "
                + "to a single scalar root.", DescribeRole.Definition),
            Statement("points_apply", "The weighted sum formula",
                "Multiply the idempotent-weighted sum of the normalized actions by the scalar."),
            Statement("points_natural", "Base change on all coefficient rings",
                "Transporting the idempotents and the scalar commutes with applying the assembled "
                + "action to transported coordinates."),
            Statement("twistedMul", "Twisted convolution",
                "The quotient partition is convolved in the order of the quotient group. The new "
                + "scalar is the product of the two scalars times the sum of c(q,r) weighted by "
                + "the common idempotents of q and r.", DescribeRole.Definition),
            Paragraph(Text("Projecting to the partition gives the quotient map to the finite constant "
                + "group Q. Its kernel consists of pairs (δ_1,u), with u in μ_(m−1) of the coefficient "
                + "ring. The identities c(1,q)=c(q,1)=1 make this kernel central. Over K the rational "
                + "section is q ↦ (δ_q,1), where δ_q is the partition supported at q. Its multiplication "
                + "defect is c(q,r).")),
            Statement("points_mul", "The group operation",
                "Composition of automorphisms corresponds to the twisted convolution of point data."),
            Statement("pointsMulEquiv", "The full group at each coefficient algebra",
                "The bijection from point data respects multiplication, including on algebras with "
                + "nilpotent coefficients and on the zero algebra.", DescribeRole.Definition),
            Statement("baseChange_apply", "Transport of the actual automorphisms",
                "The base-change map acts by applying the coefficient map to all coordinates."),
            Statement("pointsIso", "Natural isomorphism of group-valued functors",
                "The group equivalences assemble over the category of commutative K-algebras. "
                + "On each algebra homomorphism the scalar and the idempotents are mapped "
                + "coefficientwise.", DescribeRole.Definition),
            Statement("coordinatePointsIso", "Representing the underlying functor",
                "The coordinate algebra is the tensor product of the quotient by X^(m−1)−1 "
                + "and the function algebra on Q. The group structure on its points is the "
                + "twisted convolution. By Yoneda, the natural group-valued isomorphism together with "
                + "this representation identifies the affine automorphism group scheme with the "
                + "cocycle extension.",
                DescribeRole.Definition),
            Paragraph(Text("Write n for m−1. In an abstract central extension of the constant group Q "
                + "by μ_n, a normalized rational section s gives the cocycle "
                + "c(q,r)=s(q)s(r)s(qr)⁻¹ in the central kernel μ_n(K). Translating by s(q) "
                + "identifies each fibre with μ_n and gives the twisted law above. The Lean "
                + "isomorphisms start with c and construct the represented automorphism functor.")),
            Paragraph(Text("The scalar kernel μ_n may be nonsplit or nonreduced. If a quotient fibre is "
                + "given by z^n=b for b outside (K×)^n, it has no K-point and the projection has no "
                + "rational section.")))));
}
