using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48MixedRungGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The pointwise weight-four rung pairing at central charge 48",
        H("The pointwise weight-four rung pairing at central charge 48"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("c48-rung-shifted-mode-commutator"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedRungGram.shifted_mode_commutator"),
                H("Difference of the actual mode commutators"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary states a and b of a bundled state-field vertex algebra, [a₃,b₁] − [a₂,b₂] = (a₁b)₃ + 2(a₂b)₂ + (a₃b)₁ as operators. The ordinary Borcherds sums have binomial rows (1,3,3,1) and (1,2,1). Their difference cancels the zeroth iterate.")))),
            Paragraph(Text("Use the local c = 48 OPE for four embedded weight-three primaries a, b, c and d. Let B(a,b) denote the alternating primary product and C(a,b) the weight-four primary product. The forms s and s₄ restrict the invariant symmetric form to the respective primary channels. The argument uses the normalized conformal line in grade two, the Virasoro commutator and adjoints, translation by L₋₁, positive-mode annihilation on the primary inputs and the odd primary adjoint.")),
            Describe.Lean(
                DescribeId.Create("c48-rung-gram-raw"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedRungGram.pointwise_mixed_rung_gram_raw"),
                H("Gram crossing with the full mode commutator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The pairing of a₁c with b₁d is −form(c,[a₂,b₂]d) + s₄(C(a,b),C(c,d)) + ½s(B(a,b),B(c,d)) + (75/2096)s(a,b)s(c,d) + (3/8)s(a,d)s(b,c). The odd primary adjoint moves a₁ to −a₃. Skew symmetry inside the pairing and the local OPE give the weight-four and alternating channels. The three Virasoro vacuum zero modes act on weight-three primaries by 9, 15 and −6, respectively. The grade-two line and the adjoint give a₃b = −s(a,b)ω/8. Commuting a₃ past b₁ produces the last term since b₁ω = 3b.")))),
            Describe.Lean(
                DescribeId.Create("c48-rung-gram-projected"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedRungGram.pointwise_mixed_rung_gram"),
                H("Gram crossing with the projected primary action"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write Aₐ for a₂ projected to the weight-three primaries. The paired raw commutator differs from s(c,[Aₐ,Aᵦ]d) by −(3/8)s(b,d)s(c,a) + (3/8)s(a,d)s(c,b). This follows from the vacuum component of each inner iterate and a₂(L₋₃𝟙) = 6a. In the Gram formula, the surviving crossed term with the projected commutator is (3/8)s(a,c)s(b,d).")))))));
}
