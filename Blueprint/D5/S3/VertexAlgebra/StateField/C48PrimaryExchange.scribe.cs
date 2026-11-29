using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48PrimaryExchangeDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.";

    private static DocumentBlock DescribeTheorem(string selector, string title, string explanation) =>
        Describe.Lean(
            DescribeId.Create("c48-primary-exchange-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weight-twelve primary exchange and weight-fourteen trace vanishing at central charge 48",
        H("Weight-twelve primary exchange and weight-fourteen trace vanishing at central charge 48"),
        Blocks(
            Paragraph(Text("Let P₁₂ be the grade-twelve subspace killed by all positive Virasoro modes. Write Tₙ(v) for the trace of mode 11 of v on grade n, given by the usual matrix trace on finite-dimensional grades. Take a finite basis (uᵢ) of P₁₂ and its dual (uⁱ) for the nondegenerate restriction B of the complex bilinear form.")),
            Paragraph(Text("Assume the central-charge-48 graded state-field and adjoint hypotheses of the Casimir calculation, with grade one zero, the isometric embedding of the 42,987,519-dimensional grade-three primary space, and finite-dimensional grades four through eleven with nondegenerate restricted form. Assume grade three is a conformal 11-design. The residual K of the weight-twelve Casimir after vacuum projection is then primary and has known bilinear square. See "),
                Ref("D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram"), Text(".")),
            DescribeTheorem("gradeThree_primary_exchange", "The grade-three dual-basis contraction",
                "Positive Virasoro modes kill v in P₁₂, so Virasoro adjointness makes v orthogonal to the weight-twelve vacuum descendants. The trace defect with zero vacuum representative gives T₃(v) = −B(K,v). In the sum of T₃(uᵢ)T₃(uⁱ) the two minus signs cancel. The dual-basis expansion K = ∑ᵢ B(K,uᵢ)uⁱ turns that sum into B(K,K) = 46764556031250 / 230351."),
            DescribeTheorem("primary_exchange", "The rank-one exchange across all grades",
                "In addition, assume that for each v in P₁₂ there is a weight-36 modular form on SL₂(ℤ) with q-expansion (Δ(q)/q)² times the ordinary trace series ∑ₙ Tₙ(v)qⁿ. The traces in grades zero, one and two vanish by creativity on the vacuum, vanishing of grade one, and skew symmetry with the conformal state and the positive-mode conditions, respectively. Write the ordinary trace series as q²S. Two divisions of the weight-36 form by Δ yield a weight-twelve cusp form with q-expansion S. Its coefficient at q determines the scalar multiple of Δ, so the ordinary trace series is T₃(v) times q²Δ(q). For every m and n the sum of Tₘ(uᵢ)Tₙ(uⁱ) is therefore 46764556031250 / 230351 times the product of coefficients m and n of q²Δ(q). This outer product has rank one since the scalar is nonzero and the coefficient of q³ in q²Δ(q) is 1."),
            DescribeTheorem("primary_ordinary_trace_series_fourteen_zero", "Vanishing of the ordinary weight-fourteen trace series",
                "For a weight-fourteen primary v let T be the ordinary trace series whose grade-n coefficient is the trace of mode 13 of v on grade n. Grade zero is spanned by the vacuum, grade one is zero, and grade two is spanned by the conformal state. The same low-grade calculation gives T = q²S with S of order at least one. If (Δ(q)/q)²T is the expansion of a weight-38 level-one modular form, two divisions by Δ give a weight-fourteen form with expansion S. The third division gives a weight-two form, which vanishes at level one, so T is zero."),
            DescribeTheorem("primary_ordinary_trace_series_fourteen_zero_of_shifted", "Vanishing from a holomorphic shifted trace",
                "Under the same lower-grade and primary hypotheses, it suffices that S, whose coefficient at qⁿ is the ordinary trace in grade n + 2, is the expansion of a holomorphic weight-fourteen level-one form. One division by Δ gives zero by the weight-two vanishing theorem, and T = q²S gives the ordinary trace series."),
            DescribeTheorem("projected_zeroModeTrace_fourteen_zero", "Vanishing of the compressed grade-three trace",
                "With the grade-three splitting into the finite-dimensional embedded primary space and the vacuum descendant line, and with translation given by L₋₁, the positive-mode conditions give zero vacuum diagonal. The trace of the compression of mode 13 to the primary space equals the full grade-three trace, the coefficient of T in degree three, which vanishes under the same regularized modularity hypothesis."),
            Paragraph(Text("The discriminant divisions, ordinary-series shift and weight-fourteen vanishing are adapted from lexa-ms, C48PrimaryTraceModularity.lean at research commit 9be1f20a2191e6dec80c018c81077d625a4941fa. The low-grade vanishing argument follows the skew-symmetry and creativity calculation in lexa-ms, C48Character.lean at ca0f3ae35325c884f10e242a415b3764325fd881.")))));
}
