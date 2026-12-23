using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class FiniteAffineDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine";

    private static DocumentBlock.Describe Theorem(string name, string title, string statement) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create($"{Module}.{name}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite coordinatewise affine action and the partial pair arrows on a three-axis cell.",
        H("Coordinatewise affine maps and pair arrows"),
        Blocks(
            Paragraph(Text(
                "The three axes use the RationalExtension digit tables in the order 0, 1, u, 1+u, "
                + "with u² = u+1. A cell code lies in Fin 64, and the first axis is the low digit. "
                + "The affine and arrow carriers each have a separate equivalence to Fin 4096. "
                + "Composition is written with the later operation on the left.")),
            Theorem("cellCode_val", "Little-endian cell code",
                "The value of the code of the cell (x, y, z) is x + 4(y + 4z), using the "
                + "natural-number values of the three digits."),
            Theorem("affineCode_val", "Affine code",
                "For each affine parameter pair, the code value is the shift code value "
                + "plus 64 times the scale code value."),
            Theorem("arrowCode_val", "Pair-arrow code",
                "For each pair arrow, the code value is the source code value plus 64 times "
                + "the target code value."),
            Theorem("comp_eq_some_iff", "Exact domain and result of arrow composition",
                "For arrows f, g, j, the option-valued product of g after f returns j exactly "
                + "when the target of f equals the source of g and j has the source of f "
                + "and target of g."),
            Theorem("comp_eq_none_iff", "Endpoint mismatch",
                "For arrows f and g, the option-valued product of g after f is empty exactly "
                + "when the target of f differs from the source of g."),
            Theorem("identities_and_inverses", "Arrow identities and inverses",
                "For every arrow f, composing on the left with the identity at its target "
                + "and on the right with the identity at its source both return f. Its "
                + "reverse after f returns the source identity. The product of f after "
                + "its reverse returns the target identity."),
            Theorem("id_code", "Diagonal arrow code",
                "The value of the identity-arrow code at every cell is 65 times the value of its cell code."),
            Theorem("eval_comp", "Evaluation of an affine product",
                "For all affine maps f and g and every cell x, evaluating the product of g "
                + "after f at x equals evaluating g at the output of f at x."),
            Theorem("two_probe_reconstruct", "Affine parameter reconstruction from two probes",
                "For each affine map, the zero-cell output is its shift. Adding that output "
                + "to the all-ones-cell output recovers its scale. The reconstructed pair "
                + "is the original affine parameter pair. The probe codes are 0 and 21."),
            Theorem("eq_iff_two_probes", "The two probes distinguish affine maps",
                "Two affine parameter pairs are equal exactly when their actions agree on "
                + "the zero cell and on the all-ones cell."),
            Theorem("forwardAffine_mul", "Composition of forward matrices",
                "For any affine maps g and f, the product of their forward matrices in that "
                + "order equals the forward matrix built from the scale and shift of g after f. "
                + "The rows are output cells and the columns are input cells."),
            Theorem("forwardAffine_identity", "Forward matrix of the identity",
                "The forward matrix of the affine pair with all-ones scale and zero shift "
                + "is the identity matrix."),
            Theorem("comp_constant", "Evaluation as composition with a constant",
                "For every affine map f and cell x, the product of f after the constant "
                + "at x is the constant at the value of f at x."),
            Theorem("left_zero_iff", "Classification of affine left zeroes",
                "An affine map is unchanged by every product with it on the left exactly "
                + "when it is the constant at some cell."),
            Theorem("constant_ideal", "The least nonempty two-sided ideal",
                "Both products of a constant with any affine map, in either order, are in the "
                + "set of constants. Every nonempty subset closed under both left and right "
                + "multiplication by arbitrary affine maps contains the set of constants."),
            Theorem("support_comp", "Exact support under composition",
                "For all affine maps f and g, the set of nonzero multiplier axes in "
                + "the product of g after f is the intersection of their supports."),
            Theorem("rank_comp_le", "Rank is monotone under composition",
                "For all affine maps f and g, the rank of the product of g after f "
                + "is at most the smaller of their ranks."),
            Theorem("fiber_card", "Exact size of each fiber over the image",
                "For each affine map f and each cell y in its image, the number of cells "
                + "that f sends to y is 4 raised to 3 minus the rank of f."),
            Theorem("image_card", "Exact size of the affine image",
                "For every affine map f, the number of distinct output cells is "
                + "4 raised to the number of nonzero multiplier axes."),
            Theorem("rank_stratum_card", "Sizes of the four rank strata",
                "For each r in Fin 4, the number of affine parameter pairs of rank r "
                + "is entry r of the list 64, 576, 1728, 1728, in ascending rank order."),
            Theorem("rank_drop_noninjective", "Strict rank drop gives a collision",
                "For any affine maps f and g, if the rank of g after f is strictly below "
                + "the rank of f, the action of the product on cells is non-injective."),
            Theorem("isUnit_iff_rank_three", "Units are exactly the rank-three affine maps",
                "An affine parameter pair is a unit for composition exactly when its "
                + "multiplier is nonzero on all three axes."),
            Theorem("idempotent_iff", "Coordinatewise criterion for affine idempotents",
                "An affine map squares to itself exactly when, on each axis, its scale "
                + "is zero or its scale is one and its shift is zero."),
            Theorem("planar_cancellation_counterexample", "A rank-two map fails left cancellation",
                "The affine parameters coded by 1344 and 1345 are distinct, but left "
                + "composition by the affine parameters coded by 1282 gives the same result."),
            Theorem("axis_separable_nonaffine", "An axis-separable map outside the affine carrier",
                "There is no coordinatewise affine map whose output on every cell has first "
                + "digit one exactly for input first digit two, first digit zero otherwise, "
                + "and both remaining digits zero."),
            Paragraph(Text(
                "The book's numeric examples can be checked in the two encodings. The arrow "
                + "4074 after 2709 is 4053 and the reverse product is undefined. The affine "
                + "rotor 2730 squares to 4053 and its product with that square is the identity. "
                + "The mixed rotor and reset products return 21 and 42 in opposite orders. "
                + "The planar and axial projectors 1282 and 104 give the constant 42 in either order.")))));
}
