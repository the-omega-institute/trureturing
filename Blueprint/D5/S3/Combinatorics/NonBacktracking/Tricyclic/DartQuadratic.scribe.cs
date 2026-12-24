using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class DartQuadraticDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The certified core coefficients are the rational form of the expanded-chain numerator. Each dart length is its corresponding edge length.",
        H("From rational coefficients to the real dart formula"),
        Blocks(
            Describe.Lean(DescribeId.Create("sum-dart-length"),
                DeclarationHandle.Create(Prefix + "sum_dartLength"), H("Doubled edge lengths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The total dart length is twice the total edge length."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quadratic-eq-dart-resistance"),
                DeclarationHandle.Create(Prefix + "quadratic_eq_dart_resistance"), H("Exact resistance quadratic"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rational W equals the sum of squared edge lengths plus half the double dart-interaction sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("inverse-witness-cast-eq"),
                DeclarationHandle.Create(Prefix + "inverseWitness_cast_eq"), H("Cast of the inverse"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Casting the certified right-inverse equation gives the real inverse."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fundamental-cast"),
                DeclarationHandle.Create(Prefix + "fundamental_cast"), H("Cast of the fundamental system"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rational fundamental matrix casts to I−Q+J over the reals."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quadratic-eq-real-dart-numerator"),
                DeclarationHandle.Create(Prefix + "quadratic_eq_real_dart_numerator"), H("Censored-mean numerator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Subtracting half the total dart length gives the real binomial-plus-interaction numerator of the expanded first-hit mean."))), DescribeRole.Theorem))));
}
