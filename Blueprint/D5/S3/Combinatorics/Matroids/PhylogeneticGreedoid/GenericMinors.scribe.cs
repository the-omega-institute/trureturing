using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class PhylogeneticGenericMinorsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Independent matrix variables preserve a unit leading coefficient and multiaffinity.", "evidence-not-specified-by-formal-manifest"),
        H("Independent matrix variables preserve a unit leading coefficient and multiaffinity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("phylogenetic-genericminors-coeff-weighted-genericminors"),
                DeclarationHandle.Create(Module + ".coeff_weighted_genericMinors"), H("Matching monomial isolates a term"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A matching monomial in a weighted sum with distinct column sets extracts the signed coefficient of its own determinant term and weight. The identity permutation has sign one in every characteristic."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-genericminors-coeff-sumringequiv"),
                DeclarationHandle.Create(Module + ".coeff_sumRingEquiv"), H("Coefficients of separated variables"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Successive coefficient extraction in the two variable families equals the coefficient at the combined monomial."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-genericminors-coeff-flatweightedgenericminors"),
                DeclarationHandle.Create(Module + ".coeff_flatWeightedGenericMinors"), H("Coefficient of the combined monomial"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A monomial specifying the parent matching and a weight monomial has coefficient equal to the signed weight coefficient."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-genericminors-degreeof-flatweightedgenericminors-le-one"),
                DeclarationHandle.Create(Module + ".degreeOf_flatWeightedGenericMinors_le_one"), H("Multiaffinity of the mixed polynomial"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Parent matching monomials use each variable at most once and the weights are multiaffine in disjoint descendant variables, so the degree in any variable is at most one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-genericminors-coeff-gradedgenericsum"),
                DeclarationHandle.Create(Module + ".coeff_gradedGenericSum"), H("Exponent extraction through mixing"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Extracting a group exponent of a sum of generic minors times descendant series gives the corresponding weighted polynomial sum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-genericminors-gradedgenericsum-leading"),
                DeclarationHandle.Create(Module + ".gradedGenericSum_leading"), H("A unit coefficient survives mixing"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If the terms have a common lower exponent bound and one weight at that bound has a monomial of coefficient one, the mixed sum inherits vanishing below the bound, a unit coefficient and multiaffinity at the bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-genericminors-gradedrename-comp"),
                DeclarationHandle.Create(Module + ".gradedRename_comp"), H("Composition of variable renamings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Renaming variables twice in the group algebra agrees with renaming by the composite."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-genericminors-gradedrename-leading"),
                DeclarationHandle.Create(Module + ".gradedRename_leading"), H("Injective renaming preserves the leading property"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An injective variable renaming preserves a lower exponent bound, the existence of a unit coefficient and the individual variable degree bounds."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-genericminors-genericmatrix-mul-minor"),
                DeclarationHandle.Create(Module + ".genericMatrix_mul_minor"), H("Generic parent multiplication"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The determinant after multiplying by a fresh generic matrix expands into the graded weighted sum with intermediate ordered column sets, then embeds the parent row variables into the full variable family."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-genericminors-genericmatrix-mul-leading"),
                DeclarationHandle.Create(Module + ".genericMatrix_mul_leading"), H("Leading coefficients after generic multiplication"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common lower bound, multiaffine coefficients and an attained unit coefficient in the inner minors give the corresponding strengthened property for the mixed minor."))),
                DescribeRole.Theorem))));
}
