using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CaminaFullIndex;

internal sealed class CaminaSemilinearDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/FiniteGroups/CaminaFullIndex/CaminaSemilinear";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rigidity of projective semilinear maps on determinant-one classes.",
        H("Faithfulness of the semilinear action"),
        Blocks(
            Describe.Lean(DescribeId.Create("camina-pgl-conj-field-preserves-psl"),
                DeclarationHandle.Create(Gid + ".pgl_conj_field_preserves_psl"),
                H("Preservation of PSL"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Applying a field automorphism followed by projective conjugation sends each projective image of a determinant-one matrix to another such image."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-pgl-eq-one-and-field-eq-one-of-centralizes-psl"),
                DeclarationHandle.Create(Gid + ".pgl_eq_one_and_field_eq_one_of_centralizes_psl"),
                H("Faithfulness from transvections"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("For nontrivial index type and nonzero transvection trace, a projective semilinear map that fixes all determinant-one projective classes has identity projective and field components. The entry-one transvections force the linear part to be scalar, and varying the entry forces the field automorphism to fix the field."))),
                DescribeRole.Theorem))));
}
