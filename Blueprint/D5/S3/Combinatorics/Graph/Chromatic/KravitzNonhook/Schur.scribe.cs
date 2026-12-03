using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook;

internal sealed class SchurDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/kravitz2026epositive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-variable Schur expansion and extraction",
        H("Finite-variable Schur expansion and extraction"),
        Blocks(
            Describe.Lean(DescribeId.Create("schur"),
                DeclarationHandle.Create(Owner + ".schur"),
                H("Schur determinant quotient"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Divide the alternant at λ plus the staircase by the Vandermonde in the fraction ring."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("schur-coefficient"),
                DeclarationHandle.Create(Owner + ".schurCoefficient"),
                H("Schur coefficient readout"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("In the product of the Vandermonde and the input polynomial, take the monomial coefficient at the index plus the staircase."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("schur-coefficient-eq-of-expansion"),
                DeclarationHandle.Create(Owner + ".schurCoefficient_eq_of_expansion"),
                H("Coefficient in a Schur expansion"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("If an integer polynomial is presented in the fraction ring as a finite integral combination of determinant quotients at weakly decreasing tuples, then its alternant readout at a weakly decreasing tuple equals the scalar assigned to the tuple in that finite set, and is zero outside the set. Distinct strictly decreasing shifted exponents have disjoint permutation orbits."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("chromatic-schur-expansion"),
                DeclarationHandle.Create(Owner + ".chromatic_schur_expansion"),
                H("Schur expansion of the proper-coloring polynomial"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any finite simple graph and any finite palette, its proper-coloring polynomial admits a finite expansion in Schur determinant quotients at weakly decreasing nonnegative tuples with integral coefficients given by the alternant readout. Color relabeling proves symmetry. Multiplication by the Vandermonde makes the polynomial alternating, whose signed exponent orbits give the expansion."))),
                DescribeRole.Theorem))));
}
