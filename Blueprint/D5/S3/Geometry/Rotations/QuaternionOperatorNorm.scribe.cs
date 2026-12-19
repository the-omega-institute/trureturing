using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations;

internal sealed class QuaternionOperatorNormDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Rotations/QuaternionOperatorNorm.";

    private static DocumentBlock Result(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/LieTheory/omegainstitute2026quantumgeometry")),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Euclidean operator norm of quaternion rotation errors.",
        H("Quaternion lifts of two-axis splitting errors"),
        Blocks(
            Result("operator-distance", "norm_rotation_sub", "Exact operator distance",
                "For unit lifts p and q, the induced Euclidean operator norm of the difference "
                + "of their conjugations is twice the imaginary length of the relative lift p̄q. "
                + "Unit left and right multiplication turn the pointwise difference into a "
                + "commutator with p̄q. A unit probe perpendicular to its imaginary part attains "
                + "the bound, including when that imaginary part is zero."),
            Result("half-angle", "exp_generator", "The exponential of the cross-product generator",
                "On Euclidean three-space the generator sends x to a × x. Embedding x "
                + "as a pure quaternion identifies the generator with half the commutator "
                + "by the embedded axis. The exponential acts by conjugation by the exponential "
                + "of the pure half-axis."),
            Result("ordered-error", "norm_trotter_error", "The ordered product error",
                "In the operator product the right factor acts first. The lift of the repeated "
                + "product uses the same multiplication order, and the target uses the sum "
                + "of the axis vectors. The relative imaginary length gives the exact error "
                + "for each natural step count."),
            Result("reversal", "norm_trotter_error_reverse", "Invariance under reversal",
                "The two step lifts have the same real part. Their real inner products with "
                + "the target lift also agree because the target's imaginary part lies in the "
                + "axis span. The quadratic identity for powers of a unit quaternion propagates "
                + "this agreement to every step count. For unit relative lifts, equal real parts "
                + "give equal imaginary lengths."),
            Result("commuting", "trotter_eq_of_cross_eq_zero", "Exactness for commuting axes",
                "A zero cross product makes the pure generators commute, so every positive "
                + "step count yields the target exactly. This includes opposite axes with zero sum."),
            Result("full-turn", "exp_generator_full_turn", "Identity at a full turn",
                "When the axis length is an integral multiple of two pi, the lift has zero "
                + "imaginary part and its real part has square one. Its conjugation is the identity."),
            Result("symmetric-conjugation", "trotter_symmetric_conjugation",
                "Conjugation of the symmetric product",
                "Conjugating each symmetric half-step, full-step, half-step product by the first "
                + "half-step gives the ordered product. The same conjugation applies to every power."),
            Result("endpoint-limit", "tendsto_endpoint_conjugation", "First-order endpoint contribution",
                "Conjugate the target by the first half-step and subtract the target. The norm "
                + "divided by the positive step size tends to half the cross-product length times "
                + "the absolute sinc of half the length of the summed axis. The limit follows by "
                + "differentiating the relative quaternion at the identity. The sinc uses value "
                + "one at zero."),
            Result("first-limit", "tendsto_trotter_error", "Sharp first-order limit",
                "For any two real rotation vectors, multiply the operator norm of the ordered "
                + "product error by the number of steps. The limit is half the cross-product "
                + "length times the absolute sinc of half the summed axis length. The symmetric "
                + "step and the exact summed-axis step agree through second order. The bound "
                + "on differences of powers makes their contribution vanish at the first-order scale."),
            Paragraph(Text("It follows that the first-order coefficient vanishes exactly when "
                + "the cross product is zero or the summed-axis length is a positive integral "
                + "multiple of two pi. At zero, sinc equals one. At a positive argument, "
                + "sinc is sine divided by that argument, so its zeros there are the positive "
                + "integral multiples of pi. The argument is half the summed-axis length.")),
            Result("full-turn-error", "norm_trotter_error_full_turn", "Exact full-turn error",
                "At a full turn, take arccos of the real part of the unit step lift. Multiply this "
                + "half-angle by the step count and take twice the absolute sine to obtain the "
                + "operator norm error."),
            Result("step-scalar", "step_lift_re", "The scalar part of the step lift",
                "The scalar part is the product of the two half-angle cosines minus the axis "
                + "dot product times the two normalized half-angle sine factors and the "
                + "square of half the step size."))));
}
