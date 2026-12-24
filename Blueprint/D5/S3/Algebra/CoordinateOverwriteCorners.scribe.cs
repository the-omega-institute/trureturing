using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class CoordinateOverwriteCornersDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CoordinateOverwriteCorners.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Describe the four evaluations of two opposite coordinate overwrite compositions, recover an omitted corner, and count all separating ordered pairs.",
        H("Opposite Coordinate Overwrites and Four-Corner Recovery"),
        Blocks(
            Paragraph(Text("A coordinate can be retained or assigned a constant from its own alphabet. On each coordinate the opposite compositions agree when at least one instruction retains it, or when both write the same value. If both write different values, the outer operation wins. This is the coordinate class arising from the axiswise affine idempotent classification over a field. The statements below only require the retain-or-write form and admit arbitrary different alphabet types on different coordinates.")),
            Entry("overwrite-code", "Overwrite", "Coordinate instructions",
                "A family of optional values, with no value meaning retention and a supplied value meaning a constant assignment."),
            Entry("overwrite-eval", "eval", "Evaluation",
                "At each coordinate, take the assigned value when present and otherwise the input coordinate."),
            Entry("overwrite-corner", "corner", "The two-input output rectangle",
                "The first Boolean tag selects the order of composition and the second selects the input. The tags false and true on the first coordinate mean P after Q and Q after P respectively."),
            Entry("overwrite-conflict", "conflict", "Order witness",
                "Both instructions are constant assignments and the two assigned values differ."),
            Entry("overwrite-input-witness", "inputWitness", "Input witness",
                "Both instructions retain the coordinate and the two inputs have different values there."),
            Theorem("overwrite-corner-equality", "corner_eq_iff", "Exact collision criterion",
                "Two tagged outputs are equal exactly when their order tags agree or there is no order witness, and their input tags agree or there is no input witness.",
                "At each coordinate the output either depends only on the chosen input, only on the order, or is constant over the four corners. The local equality is the conjunction of the two corresponding tag conditions. Equality of the entire output is equality at every coordinate."),
            Theorem("overwrite-corner-distinct", "injective_corner_iff", "Four distinct outputs",
                "All four outputs are distinct exactly when an input witness and an order witness both exist. Their coordinates must differ because the first retains and the second writes.",
                "With both witnesses, equality of outputs forces equality of both tags. Without an input witness, the two inputs give identical outputs in a fixed order. Without an order witness, the two orders give identical outputs on a fixed input."),
            Entry("overwrite-complete", "complete", "Ternary completion",
                "Return the third value if the first two agree. If the first and third agree return the second. In the remaining case return the first."),
            Theorem("overwrite-completion", "complete_corner", "Any missing corner",
                "For any choice of omitted order and input tags, the ternary rule applied coordinatewise to the other three outputs recovers the omitted output, even for degenerate rectangles. The rule needs decidable equality only on the coordinate being evaluated.",
                "At a coordinate all four values agree, or their values occur in equal pairs determined by just one of the two tags. If the values are different, among the three retained values two coincide and the remaining one equals the omitted value."),
            Theorem("overwrite-faithfulness", "eval_injective", "Faithfulness of instructions",
                "If each coordinate alphabet has at least two values, an overwrite instruction is determined by its map on the product.",
                "Vary one input coordinate while holding an arbitrary common background fixed. Retention distinguishes two values whereas a constant assignment does not. Equal constant actions have equal assigned values. In a singleton alphabet retention and writing its unique value have the same action."),
            Entry("overwrite-separating-pairs", "separatingPairs", "Separating ordered pairs",
                "In a finite product of finite alphabets, take the finite set of ordered instruction pairs whose four tagged outputs are pairwise distinct."),
            Theorem("overwrite-pair-count", "card_separatingPairs", "Exact product count",
                "On coordinate i let q_i be its alphabet size, L_i be (q_i+1)^2, M_i be 1+3q_i, and let epsilon_i be one when the two input coordinates differ and zero otherwise. The count is the product of L_i minus the product of L_i-epsilon_i, then minus the difference of the product of M_i and the product of M_i-epsilon_i. This grouped subtraction is valid over natural numbers. If every coordinate alphabet is nontrivial, faithfulness makes the count also the number of distinct ordered pairs of maps. For a uniform alphabet of q values on n coordinates and Hamming distance h, the resulting products are L^n, (L-1)^h L^(n-h), M^n and (M-1)^h M^(n-h).",
                "There are L_i ordered local pairs. The local pairs with no conflict are in bijection with the pair of two retaining instructions together with three copies of the alphabet, for the two possible single writes and the equal double write. Removing the unique double retention pair on coordinates where the inputs differ eliminates every input witness. Each missing-witness event and their intersection thus factor into coordinate products. Subtract their union using finite-set inclusion-exclusion and the four-output criterion."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
