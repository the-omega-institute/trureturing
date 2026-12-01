using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PStability;

internal sealed class AppendixDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PStability/Appendix.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting graphs with signed degree constraints gives the two comparison bounds for the normalized ratios.",
        H("Finite perturbation comparisons"),
        Blocks(
            Paragraph(Text("All graphs live on one fixed finite label type. Integer degrees make an impossible negative degree vector yield an empty realization fiber. Edge deletion, local switches and complementation give the inequalities of Erd\u0151s, Mikl\u00f3s and Soukup, Appendix Theorem 6.2(a,c) (arXiv:2405.12013v2).")),
            Describe.Lean(
                DescribeId.Create("zdeg"), DeclarationHandle.Create(Owner + "zdeg"),
                H("Signed vertex degree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("View the number of neighbors as an integer."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mark"), DeclarationHandle.Create(Owner + "mark"),
                H("A label indicator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The mark is one at the selected label and zero elsewhere."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("base"), DeclarationHandle.Create(Owner + "Base"),
                H("Signed base fiber"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the graphs whose integer degrees agree pointwise with the given vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("perturbed"), DeclarationHandle.Create(Owner + "Perturbed"),
                H("Signed perturbation fiber"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A graph belongs if there are distinct ordered labels at which the two prescribed integer changes give its degree vector. Each graph is counted once."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("up"), DeclarationHandle.Create(Owner + "Up"),
                H("The upward fiber"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Increase both selected degrees by one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("down"), DeclarationHandle.Create(Owner + "Down"),
                H("The downward fiber"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Decrease both selected degrees by one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mixed"), DeclarationHandle.Create(Owner + "Mixed"),
                H("The mixed fiber"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Decrease the first degree by one and increase the second degree by one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("up-count-le"), DeclarationHandle.Create(Owner + "up_count_le"),
                H("Upper comparison for the upward count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Delete an edge incident with an increased vertex. If the edge meets the other increased vertex, the result is a base graph. Otherwise it belongs to the mixed fiber."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mixed-count-le-up"), DeclarationHandle.Create(Owner + "mixed_count_le_up"),
                H("Upper comparison for the mixed count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A missing edge at the decreased vertex gives a two-label recovery record. The other case uses a switch and a four-label record. Both recover the mixed graph from an upward graph."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("compl-degree"), DeclarationHandle.Create(Owner + "complDegree"),
                H("The complement degree vector"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract the current degree and one from the number of labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("down-count-le"), DeclarationHandle.Create(Owner + "down_count_le"),
                H("Upper comparison for the downward count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Complementation turns downward perturbations into upward perturbations and exchanges the two labels of a mixed perturbation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mixed-count-le-down"), DeclarationHandle.Create(Owner + "mixed_count_le_down"),
                H("Upper comparison by the downward count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use complementation in the comparison between mixed and upward fibers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("base-equiv"), DeclarationHandle.Create(Owner + "baseEquiv"),
                H("Natural and signed base fibers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The natural vertex degree determines the signed degree after casting."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("base-count-eq"), DeclarationHandle.Create(Owner + "base_count_eq"),
                H("Agreement of base counts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The fiber equivalence preserves the realization count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("up-count-eq"), DeclarationHandle.Create(Owner + "up_count_eq"),
                H("Upward count split over unordered pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a given graph its integer degree difference determines the two increased labels as an unordered pair."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-pair"), DeclarationHandle.Create(Owner + "signedPair"),
                H("Signed change on an unordered pair"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the same integer increment at the two labels of the unordered pair."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("down-count-eq"), DeclarationHandle.Create(Owner + "down_count_eq"),
                H("Downward count split over unordered pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The degree difference of minus one identifies the two decreased labels uniquely as an unordered pair."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-pair"), DeclarationHandle.Create(Owner + "OrderedPair"),
                H("Distinct ordered labels"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Order distinguishes the roles of the decreased and increased labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-mixed"), DeclarationHandle.Create(Owner + "signedMixed"),
                H("Signed change on an ordered pair"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract the indicator of the first label and add the indicator of the second."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mixed-count-eq"), DeclarationHandle.Create(Owner + "mixed_count_eq"),
                H("Mixed count split over ordered pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The degree differences of minus one and plus one identify their respective labels uniquely."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("up-ratio"), DeclarationHandle.Create(Owner + "upRatio"),
                H("The upward ratio over the reals"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cast the rational upward ratio to the reals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("down-ratio"), DeclarationHandle.Create(Owner + "downRatio"),
                H("The downward ratio"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Divide the downward count by the base realization count over the reals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mixed-ratio"), DeclarationHandle.Create(Owner + "mixedRatio"),
                H("The mixed ratio"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Divide the mixed count by the same base realization count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("up-ratio-eq"), DeclarationHandle.Create(Owner + "upRatio_eq"),
                H("The numerator of the upward ratio"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unordered pair sum can be replaced by the cardinality of the signed upward fiber."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("appendix-bounds"), DeclarationHandle.Create(Owner + "appendixBounds"),
                H("Normalized Appendix inequalities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a graphic vector the common denominator is positive. Divide the finite comparison inequalities by that denominator."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-comparison"), DeclarationHandle.Create(Owner + "normalized_comparison"),
                H("Two-sided comparison of upward and downward ratios"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive number of labels, eliminate the mixed ratio from the normalized Appendix inequalities to compare the upward and downward ratios directly."))),
                DescribeRole.Theorem))));
}
