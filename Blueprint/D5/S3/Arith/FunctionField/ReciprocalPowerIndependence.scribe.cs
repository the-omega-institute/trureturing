using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FunctionField;

internal sealed class ReciprocalPowerIndependenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/FunctionField/ReciprocalPowerIndependence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A linearly independent family of rational functions over any field.",
        H("Linear independence of reciprocal powers"),
        Blocks(
            Describe.Lean(DescribeId.Create("reciprocal-power-term"),
                DeclarationHandle.Create(Prefix + "reciprocalPowerTerm"),
                H("The rational function at each index"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Over a field K, the term at index zero is 1 in K(X). At each positive index n, the term is the reciprocal of Xⁿ − 1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("linear-independence"),
                DeclarationHandle.Create(Prefix + "linear_independent_reciprocal_powers"),
                H("Every vanishing finite relation has zero coefficients"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For every field K, every finite set of natural-number indices, "
                        + "and every choice of coefficients in K, a vanishing linear combination of "
                        + "the corresponding terms has zero coefficients at all indices in the set.")),
                    Paragraph(Text("The multiplicative valuation at infinity of the term at index n "
                        + "is exp(−n), including n = 0. For positive n, the valuation of Xⁿ strictly "
                        + "exceeds that of 1, so subtracting 1 preserves it. Nonzero coefficients "
                        + "have valuation 1. If any coefficient is nonzero, the summand at the least "
                        + "such index has strictly greatest valuation. The sum inherits this nonzero valuation.")))))));
}
