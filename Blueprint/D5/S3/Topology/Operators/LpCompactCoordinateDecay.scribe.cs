using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Operators;

internal sealed class LpCompactCoordinateDecayDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compact operators on arbitrary lp sums have cofinally vanishing diagonal coordinate compressions.",
        H("Diagonal coordinate compressions of compact operators"),
        Blocks(
            Describe.Lean(DescribeId.Create("compact-coordinate-compression-decay"),
                DeclarationHandle.Create("D5/S3/Topology/Operators/LpCompactCoordinateDecay.tendsto_norm_compression"),
                H("Cofinite decay for every exponent at least one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Topology/hancheolsenholden2009kolmogorovriesz")),
                Blocks(
                    Paragraph(Text("Let I be any type, k an RCLike field, and E and F dependent families of normed additive groups and normed k-spaces. The universes of I, k, E fibers and F fibers are independent. For p an extended nonnegative real with 1 ≤ p and an actual compact continuous linear map K:lp E p→L[k]lp F p, the real operator norms of (lp.evalCLM k F p i).comp (K.comp (lp.singleContinuousLinearMap k E p i)) tend to zero along the cofinite filter on I. The same K occurs throughout; off-diagonal blocks may be nonzero.")),
                    Paragraph(Text("For finite p, membership in lp makes the p-th powers of coordinate norms summable. Summability and the inverse-power map give pointwise cofinite decay of coordinate norms. The image of the closed unit ball lies in a genuinely compact container, even when the fibers are incomplete. On this container the real-valued coordinate norm functions are uniformly 1-Lipschitz. Equicontinuous.tendsto_uniformFun_iff_pi upgrades their pointwise convergence to uniform convergence. The uniform bound on images of unit single-coordinate inputs then bounds each compression's operator norm.")),
                    Paragraph(Text("At infinity, fix ε>0 and choose a unit input in every coordinate whose compression norm is at least ε, with full K-image norm greater than ε/2. Compactness places these images in finitely many balls of radius ε/8. Each ball can contain only finitely many chosen images: otherwise choose arbitrarily many distinct coordinates in that ball. Their input sum has infinity norm at most one, since each coordinate receives at most one unit vector. Its K-image therefore has norm at most norm(K). The output sum is within nε/8 of n times the common center, whose norm is greater than 3ε/8. For sufficiently large n these bounds contradict each other. The finite cover thus contains only finitely many exceptional coordinates.")),
                    Paragraph(Text("No completeness, countability, nonempty-index, finite-rank, finite-dimensional-fiber or approximation-property assumption is imposed. Empty and finite index types, zero fibers and infinite-dimensional fibers are included. The infinity argument bounds finite distinct-coordinate sums directly with lp.norm_le_of_forall_le; it uses neither density of finite support nor decay of arbitrary compact output coordinates."))),
                DescribeRole.Theorem),
            Paragraph(Text("Hanche-Olsen and Holden, Theorem 4, concerns real scalar sequences on the natural numbers and finite p. Its displayed proof establishes sufficiency and leaves the converse as an exercise. It anchors the classical finite-exponent compactness mechanism; the full theorem here is not attributed to that statement, and no novelty claim is made.")),
            Paragraph(Text("For the diagonal-pinching application, additionally assume every F fiber is complete and put T_i=(lp.evalCLM k F p i).comp (K.comp (lp.singleContinuousLinearMap k E p i)). Each T_i is compact by composing K with the continuous coordinate embedding and evaluation. Their operator norms are bounded by norm(K), since both coordinate maps have operator norm at most one. Apply LpBlockCompactness.isCompactOperator_mapCLM_iff with this T, bound B=norm(K), nonnegativity of the operator norm, and the cofinite decay proved here. The resulting lp.mapCLM is compact and has the diagonal compressions of the original K as its blocks. Completeness is needed for this assembly step; it is not a hypothesis of the compression-decay theorem. No essential-norm identity, quantum-channel statement or physical interpretation is asserted.")))));
}
