using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites;

internal sealed class TenArcWitnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A ten-arc ornament attains the bound on an edgeless three-vertex base.",
        H("Attaining weighted attachment"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-weighted-three-sites-ten-arc-witness"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/TenArcWitness.tenArcWitness"),
            H("Ten-arc witness"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                Call("UnshiftedAttachment", D(3), Call("edgeless", Call("Fin", D(3))),
                    F.Id("baseLabel"), F.Id("witness"), F.Id("witnessLabel")),
                FormulaLogicOperator.And,
                new Formula.Relation(Call("edgeCount", F.Id("witness")),
                    FormulaRelationOperator.Equal, D(1, 0))))),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("The base has labels 1, 2 and 3. The ornament has labels 4 through 14 "
                    + "and arcs 4→5, 4→8, 5→6, 6→8, 7→14, 8→13, 9→12, 12→7, 13→9 and 14→4. "
                    + "Labels 10 and 11 are isolated.")),
                Paragraph(Text("In increasing ornament label order the internal weights are "
                    + "(1, −2, −3, −2, −3, 1, 0, 0, 2, −1, 3). The equal positive and negative "
                    + "label sums at sites 1, 2 and 3 are 13, 12 and 14. Every vertex has weight zero "
                    + "after adding the weighted cross arcs."))),
            DescribeRole.Theorem))));
}
