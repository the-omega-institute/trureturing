using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48CasimirVacuumProjectionDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string title, string statement, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create("c48-casimir-vacuum-projection-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weight-twelve Casimir vacuum projection at central charge 48",
        H("Weight-twelve Casimir vacuum projection at central charge 48"),
        Blocks(
            Paragraph(Text("The Casimir Ward calculation and rational coordinates are due to lexa-ms in the c=48 research checkpoint d4bd775d9401ff077706315ede318025a6cf04b7, C48CasimirTrace.lean. The primary commutator and translation identity come from C48MixedPrimaryTrace.lean, and the bounded word enumeration comes from C48VacuumWordTrace.lean at the same checkpoint.")),
            Paragraph(Text("Work over ℂ with the central-charge-48 Virasoro relations and the lower-grade hypotheses of C48LowerPairTrace, including a symmetric complex bilinear form normalized on the vacuum. Grade one vanishes. The image of P is the grade-three primary summand and L₀ acts on it by 3. Translation is L₋₁. The form pulls back to the nondegenerate form s on P, sends L₋ᵣ to Lᵣ under adjunction, and sends the jth mode of an embedded primary to minus its (4−j)th mode.")),
            DescribeDeclaration("virasoro_casimir", "Positive Virasoro action on ordinary Casimirs",
                "For integers n and m with m>0, Lₘ takes the ordinary Casimir Cₙ to (n+2m−3)Cₙ₋ₘ. In each dual-basis summand the positive mode kills the dual primary, leaving the primary commutator against mode 5−n."),
            DescribeDeclaration("casimir_zero", "The weight-zero Casimir",
                "At weight zero the Casimir is minus the size of the chosen basis times the vacuum. The primary adjoint turns mode 5 into minus the creation mode, and each dual-basis term pairs to −1."),
            DescribeDeclaration("vacuumWord_pair_casimir", "Ward pairings with vacuum descendants",
                "For a word of positive integers, transfer its negative Virasoro modes across the form in reverse order. Acting on the Casimir whose weight is the sum of the word gives the product of Ward coefficients times the weight-zero Casimir. Pairing with the normalized vacuum gives the corresponding Gram right-hand side."),
            DescribeDeclaration("vacuumWordTwelve", "The twenty-one words at weight twelve",
                "Index the descending partitions of twelve into parts at least two by Fin 21, in the order used for rows and columns of the Gram matrix.",
                DescribeRole.Definition),
            DescribeDeclaration("vacuumCoeffTwelve", "Rational projection coordinates",
                "The twenty-one rational coordinates solve the vacuum Gram system for a primary basis of size 42,987,519. The right-hand side is −42,987,519 times the weight-three Ward factor for each word.",
                DescribeRole.Definition),
            DescribeDeclaration("descendantLevel_twelve_eq_word_span", "Spanning the weight-twelve vacuum level",
                "The partition words span the full weight-twelve Virasoro vacuum descendant level. The word ordering theorem reduces to descending words with parts at least two, and a finite check covers all such words of sum twelve."),
            DescribeDeclaration("vacuumProjectionTwelve", "The vacuum projection vector",
                "Form the linear combination of vacuum words with the rational projection coordinates embedded in ℂ.",
                DescribeRole.Definition),
            DescribeDeclaration("casimirResidualTwelve", "The Casimir residual",
                "Subtract the vacuum projection vector from the ordinary weight-twelve Casimir.",
                DescribeRole.Definition),
            DescribeDeclaration("vacuumLevel_twelve_nondegenerate", "Nondegeneracy of the weight-twelve vacuum form",
                "The 21 by 21 Gram matrix has nonzero rational elimination pivots. The elimination proof gives a trivial kernel over ℂ. The Ward matrix agrees with the bilinear form on the spanning words, so the restricted form on the full vacuum level is nondegenerate."),
            DescribeDeclaration("casimirTwelve_vacuumProjection", "Orthogonal vacuum projection of the weight-twelve Casimir",
                "For a primary basis of size 42,987,519, the projection vector is in the full weight-twelve vacuum level and the Casimir residual pairs to zero with that level. The exact row identities equate the projection and Casimir pairings on each spanning word. Nondegeneracy gives uniqueness of the projection."),
            DescribeDeclaration("vacuumProjectionTwelve_square", "Invariant bilinear square of the vacuum projection",
                "Pair the projection with itself by multiplying each rational coordinate by the corresponding Ward right-hand side and summing. This gives exactly 4863602296470227101155 / 3685616 for the vacuum projection vector."))));
}
