using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GeneralizedCayley;

internal sealed class PairedBlockDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GeneralizedCayley/PairedBlock.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform selections in paired complete bipartite blocks.",
        H("Paired Block"),
        Blocks(
            Paragraph(Text("Cyclic differences partition the complete bipartite cells into disjoint degree-one layers. Pairing the selected layer with its image under the involution gives the same count on both sides.")),
            Describe.Lean(
                DescribeId.Create("select-paired-block"),
                DeclarationHandle.Create(Prefix + "select_paired_block"),
                H("select_paired_block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {A : Type u_1} {n : ℕ} [NeZero n] (left right : A → ZMod n) (c b : ℕ) (labels : (x y : ZMod n) → { a // left a = x ∧ right a = y } ≃ Fin c), b ≤ n * c → ∃ S, (∀ (x : ZMod n), (S ∩ {a | left a = x}).ncard = b) ∧ ∀ (y : ZMod n), (S ∩ {a | right a = y}).ncard = b"))),
                DescribeRole.Theorem))));
}
