using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class FixedCarrierContrastRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What rank bound suffices for all three readings on one fixed group?",
        H("Uniform Gram rank on the fixed carrier C₆ × ℤ"),
        Blocks(Describe.Lean(DescribeId.Create("thm-ch01-fixed-carrier-gram-rank"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/FixedCarrierContrastRank.covers_all_readings_iff_five_le"),
            H("Five is the least uniform real Gram-rank budget"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Fix the additive group G = (ℤ/6ℤ) × ℤ and a natural-number rank "
                    + "budget r. For each rational pair t, d with 0 ≤ t and d² ≤ 1 − t, seek a "
                    + "rational kernel K on G and points g, h in G with K(0, g) = t, "
                    + "K(0, h) = (1 + d)/2, and K(g, h) = (1 − d)/2. The mixed readings sum "
                    + "to one and their signed difference is d.")),
                Paragraph(Text("The kernel is symmetric and invariant under simultaneous "
                    + "translation of both arguments. Its values lie in [0, 1], it takes the "
                    + "value one exactly on the diagonal, and K(0, (3, 0)) = 0 for every "
                    + "target pair. For every finite tuple in G, the matrix of kernel values "
                    + "viewed over ℝ is positive semidefinite and has rank at most r. A kernel "
                    + "and two sample points exist for every admissible pair exactly when r ≥ 5.")),
                Paragraph(Text("The saturated pair t = 8/9 and d = 1/3 has d² = 1 − t = 1/9. "
                    + "Its mixed readings are K(0, h) = 2/3 and K(g, h) = 1/3. The lower bound "
                    + "applies the rank-four obstruction from the saturation argument. It uses "
                    + "the diagonal-one specialization of the reflected Gram bound, along with "
                    + "nonnegativity and saturation, to force K(0, g − h − h) = 0 and then "
                    + "derive an identity of full kernel rows. In rank at most four the row identity and "
                    + "reflected zero force a rational phase coordinate b satisfying d² + 3b² = 1 "
                    + "for nonzero saturated d. At d = 1/3 this requires b² = 8/27. Its reduced "
                    + "numerator 8 lies strictly between the squares 4 and 9. The overlap and "
                    + "signed contrast alone give the obstruction under the kernel hypotheses.")),
                Paragraph(Text("The upper bound builds whole-group kernels from functions of the "
                    + "cyclic and integer coordinates, with at most five real Gram coordinates. "
                    + "At the cyclic half-turn (3, 0), the cyclic phase has real part −1 and "
                    + "the integer phase is one. In the weighted construction, both sign "
                    + "characters also give −1 there, and the weights sum to one, so this "
                    + "contribution cancels the constant term. In the tensor construction, "
                    + "the phase product at that displacement is −1 and cancels the constant "
                    + "term directly. Thus the same displacement gives zero for every target. "
                    + "The construction can change the phase, weights, and sample points with "
                    + "the target readings. All these choices are made using the same "
                    + "group (ℤ/6ℤ) × ℤ."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/FixedCarrierGramRank/Lower")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/FixedCarrierGramRank/Upper"))
        ]));
}
