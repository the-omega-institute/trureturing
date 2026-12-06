using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuadraticGauss;

internal sealed class QuadraticEnhancementDocument : IScribeDocumentDefinition
{
    private static DocumentBlock Result(string id, string declaration, string title, string text) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create("D5/S3/Topology/QuadraticGauss/QuadraticEnhancement." + declaration),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Marked mod-four quadratic Gauss responses",
        H("Quadratic enhancements and their exact absolute response fibers"),
        Blocks(
            Paragraph(Text("Fix a finite binary vector space, a symmetric nondegenerate bilinear " +
                "pairing, and at least one enhancement into the additive group of residues modulo four. " +
                "The polar term uses the additive embedding sending the nonzero binary element to two. " +
                "The complex phase is Mathlib's additive character associated to the primitive fourth " +
                "root i. Each probe is a fixed, labeled vector; simultaneous relabeling is a different " +
                "comparison problem. This realizes the finite algebraic target of research direction C1 " +
                "in https://github.com/the-omega-institute/trureturing-books/pull/8173.")),
            Result("enhancement-parity", "parity",
                "The pairing fixes the parity of every enhancement value",
                "Apply the enhancement law to a vector added to itself. Its sum is zero, so the " +
                "mod-four identity forces reduction modulo two to equal the diagonal pairing."),
            Result("enhancement-difference", "difference_spec",
                "Two enhancements differ by twice a linear binary functional",
                "Their polar terms cancel under subtraction. The difference has even values, " +
                "and the inverse of the additive embedding on even residues is a linear functional. " +
                "This construction does not identify the additive embedding with a ring map."),
            Result("enhancement-torsor", "twist_differenceVector",
                "Every enhancement is a twist of a chosen base enhancement",
                "Use the existing linear equivalence from a nondegenerate pairing to the vector-space " +
                "dual. Its inverse turns the difference functional into the twisting vector. " +
                "The theorem assumes a base enhancement; it does not assert a geometric realization."),
            Result("enhancement-twist-faithful", "twist_injective",
                "The twisting vector is unique",
                "Equality of twisted enhancements cancels the base value. Injectivity of the even " +
                "embedding and nondegeneracy of the pairing then give equality of the vectors."),
            Result("enhancement-normalized-kernel", "normalized_twist_iff",
                "Normalized responses have the linear annihilator ambiguity",
                "After division by the nonzero zero-background response, a twist is invisible " +
                "precisely when its vector is orthogonal to the span of the probes. This comparison " +
                "has no remaining mod-four baseline condition."),
            Result("enhancement-normalized-reconstruction", "normalized_injective_iff",
                "Normalized responses reconstruct all enhancements exactly for spanning probes",
                "Use the pairing torsor to compare any two enhancements. The normalized ambiguity " +
                "is trivial exactly when the probe span has zero orthogonal complement, which " +
                "nondegeneracy identifies with spanning the full space. Empty probes and dimension " +
                "zero are included. A measured ratio still requires its baseline measurement; " +
                "this result does not count raw absolute samples."),
            Result("enhancement-absolute-twist", "absolute_twist_iff",
                "Absolute response equality retains a mod-four baseline condition",
                "Apply the generic finite quadratic-phase Gauss theorem through the faithful fourth-root " +
                "character. A twist is invisible at a probe precisely when the enhancement value at the " +
                "twisting vector plus twice its pairing with that probe is zero modulo four. " +
                "The response is the unnormalized sum; division by the common positive square root " +
                "of the space cardinality preserves every equality here."),
            Result("enhancement-absolute-fiber", "absolute_fiber_iff",
                "The full fiber is an orthogonality condition and one baseline equation",
                "Choose one probe from a nonempty probe set and span all probe differences from it. " +
                "The invisible twisting vectors lie in the orthogonal complement of this span and " +
                "satisfy the single baseline equation at the chosen probe. This final zero set need " +
                "not be a linear subspace. Removing the baseline equation would incorrectly replace " +
                "absolute responses by normalized response ratios."),
            Result("enhancement-absolute-injectivity", "absolute_injective_iff",
                "Isotropic vectors exactly obstruct reconstruction of all enhancements",
                "For a nonempty probe set, absolute responses distinguish all enhancements exactly " +
                "when the probe-difference orthogonal complement contains no nonzero vector whose " +
                "self-pairing is zero. For necessity, a nonzero isotropic vector allows a base " +
                "enhancement to be adjusted so that its twist is invisible. This is a statement " +
                "about injectivity on all enhancements: it does not claim that every individual " +
                "enhancement has an invisible twist whenever injectivity fails."),
            Paragraph(Text("These are finite algebraic reconstruction statements. They do not construct " +
                "a Pin-minus surface, prove a bordism classification, identify a Wilson-Dirac Pfaffian " +
                "with a Gauss response, or establish continuum convergence of a lattice model.")))));
}
