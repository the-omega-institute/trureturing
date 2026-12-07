using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CaminaFullIndex;

internal sealed class CaminaPSLSimplicityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/FiniteGroups/CaminaFullIndex/CaminaPSLSimplicity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transvections and simplicity in projective dimension at least three.",
        H("Simplicity in projective dimension at least three"),
        Blocks(
            Describe.Lean(DescribeId.Create("camina-psl-commutator-eq-top"),
                DeclarationHandle.Create(Gid + ".psl_commutator_eq_top"),
                H("Perfectness of the projective special linear group"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Over a field in dimension at least three the commutator subgroup of PSL is the top subgroup. Elementary transvections are commutators and generate SL, so their images generate PSL."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-psl-simple"),
                DeclarationHandle.Create(Gid + ".psl_simple"),
                H("Simplicity of the projective special linear group"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Over a field in dimension at least three, PSL is simple by its faithful action on projective space and the Iwasawa structure."))),
                DescribeRole.Theorem))));
}
