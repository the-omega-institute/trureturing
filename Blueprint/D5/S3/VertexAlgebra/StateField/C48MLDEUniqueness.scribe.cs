using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48MLDEUniquenessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniqueness for the fourth-order modular linear differential equation at central charge 48",
        H("The Central-Charge-48 MLDE"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("c48-mlde-uniqueness"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MLDEUniqueness.eq_of_solutions"),
                H("The constant coefficient determines a formal solution"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write the Laurent series as q⁻²f(q). The operator on f specializes "
                        + "the fourth-order equation of Tuite and Van (arXiv:1401.5229, "
                        + "Section 6, ℓ = 3) to central charge 48. For any fixed "
                        + "complex formal coefficient series E₂, E₄ and E₆ with respective "
                        + "constant coefficients −1/12, 1/720 and −1/30240, two formal "
                        + "solutions with equal constant coefficients coincide.")),
                    Paragraph(Text(
                        "Factoring out q⁻² replaces the Euler operator q d/dq by q d/dq − 2. "
                        + "The difference of two solutions solves the same linear equation. "
                        + "If its earlier coefficients vanish, only the constant terms of "
                        + "E₂, E₄ and E₆ can contribute to the equation in degree n. The "
                        + "multiplier of the degree-n coefficient is the indicial polynomial "
                        + "evaluated at n − 2. "
                        + "The polynomial factors as (x + 2)(27737(x − 1)³ + 712(x − 1) + 225). "
                        + "The cubic is positive at integers x ≥ 1 and negative at integers "
                        + "x ≤ 0. The multiplier is therefore nonzero for n > 0. Starting "
                        + "with equality in degree zero, induction gives equality in every degree."))),
                DescribeRole.Theorem))));
}
