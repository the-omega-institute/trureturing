using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class WeightedPairedNormalizedAutomorphismCocycleDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.";
    private const string Digest = "The normalized section and scalar cocycle of weighted paired automorphisms.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static DocumentBlock Statement(string name, string title, string text,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Survey), Blocks(Paragraph(Text(text))), role);

    private static DocumentBlock Definition(string name, string title, string text) =>
        Statement(name, title, text, DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("The central extension of normalized weighted paired automorphisms"),
        Blocks(
            Paragraph(Text("Question 43 in the survey by Kaygorodov, Martín González and Viruel asks which "
                + "automorphism group scheme results extend to higher arity. Consider a finite loopless directed "
                + "graph over a field K, with a root v₀ joined to every vertex by a weak path. The weights are "
                + "nonzero exactly on the edges. The mixed basis products vanish. The two constant basis "
                + "products at v are eᵥ + fᵥ + ∑ᵤ w(v,u)eᵤ and eᵥ. Write n = m − 1 for arity m ≥ 2. "
                + "The binary background is Elduque and Labra, Evolution algebras, automorphisms, and graphs, "
                + "Theorem 3.2 and Example 3.5, arXiv:1902.02191.")),
            Definition("parametersGroup", "Composition of weighted lifts",
                "A lift acts on both tags by the same support permutation and the same vertex phase. "
                + "Composition of the q-lift after the r-lift takes the q-phase at r(v) times the r-phase at v."),
            Definition("liftable", "The liftable graph permutations",
                "Q₀ is the image of the group of admissible field parameters in the support automorphism group."),
            Definition("liftableQuotient", "Projection to the liftable group",
                "Keep the permutation and regard it as an element of Q₀."),
            Definition("scalar", "Scalar embedding",
                "A root of unity gives the identity permutation with that same phase at every vertex."),
            Definition("normalizedSection", "The normalized rational lift",
                "On every quotient fibre choose its unique parameter with phase one at v₀. Weak connectivity "
                + "makes the edge weight ratios determine every normalized phase from its root value."),
            Definition("multiplier", "Root evaluation",
                "The multiplier c(q,r) is the phase of the normalized q-lift at r(v₀). The r-lift acts first."),
            Statement("normalized_cocycle", "The normalized cocycle identity",
                "The values c(1,q) and c(q,1) are one. Evaluating the composition law on a third translate of "
                + "the root gives c(q,r)c(qr,t) = c(r,t)c(q,rt)."),
            Statement("central_extension", "Exactness and the rational section",
                "The scalar embedding is injective and central, and its image is the kernel of the permutation "
                + "projection. The root-normalized section is a right inverse. Every lift is its normalized "
                + "section value times its original root phase. In the resulting coordinates, multiplying "
                + "(q,z) and (r,y) gives (qr,zy c(q,r))."),
            Definition("fieldAutomorphismEquiv", "All field automorphisms",
                "For loopless support, with weights nonzero exactly on the edges and arity at least two, "
                + "acting by a weighted parameter is a group isomorphism onto the full automorphism group."),
            Definition("mapRoot", "Transport of roots of unity",
                "A unital ring homomorphism sends each scalar root to its image in the target ring."),
            Definition("ringLift", "The scalar twist of a lift",
                "Over a coefficient algebra, a labelled lift acts by the base-changed normalized parameter "
                + "multiplied by the supplied scalar root."),
            Statement("ring_lift_mul", "The law on a single ring factor",
                "Over every coefficient algebra and in positive arity, the product of scalar-twisted "
                + "lifts has label qr and scalar zy times the image of c(q,r)."),
            Definition("rowLabel", "Row permutation",
                "The matrix row convention uses the inverse of the permutation acting on the two tagged copies."),
            Statement("liftable_corner", "A unique label and scalar on a nonzero corner",
                "For the finite loopless family in arity at least two, each nonzero canonical permutation "
                + "idempotent has a unique label in Q₀ and a unique scalar root in its corner ring. "
                + "The corner action is the normalized lift of that label times the corner scalar."),
            Definition("RingPoints", "Idempotents and a scalar over a ring",
                "A point consists of a complete orthogonal family of idempotents indexed by Q₀ and one "
                + "scalar root in the coefficient ring. Its corner projections give one scalar on each "
                + "piece, including the unique scalar in any zero factor."),
            Definition("ringPointsEquiv", "The full ring-valued classification",
                "The labelled pieces assemble to a unique automorphism. Conversely its canonical "
                + "permutation idempotents and corner scalars recover a unique point. This applies to every "
                + "commutative coefficient algebra, including nonreduced algebras and the zero ring."),
            Definition("ringPointsMap", "Change of coefficient algebra",
                "Apply the ring map to each label idempotent and to the scalar root."),
            Statement("ring_points_basechange", "Naturality on coordinates",
                "For every coefficient homomorphism, reconstruction on a transported vector equals "
                + "transport of the original action. This gives entrywise base change on the natural basis."),
            Statement("ring_points_mul", "Multiplication on the common refinement",
                "Refine two partitions by multiplying their idempotents. The piece with labels q and r "
                + "contributes the action with label qr and scalar zy times the image of c(q,r), where z "
                + "and y are the two input roots. Sum these weighted actions over all pairs of labels."))));
}
