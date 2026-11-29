using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CappedConicalTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extending a categorical partition across a capped conical trace",
        H("Capped conical traces"),
        Blocks(Describe.Lean(
            DescribeId.Create("capped-conical-trace-extends-both-colours"),
            DeclarationHandle.Create("D5/S3/Topology/StableCategory/CappedConicalTrace.extends_categorical_partition"),
            H("A capped conical trace extends both colour classes"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
            Blocks(
                Paragraph(Text("The shared support contains the common vertices and an apex for the incoming core. "
                    + "The core contains all incoming singletons, and adjoining the apex to the intersection "
                    + "of any incoming face with the support gives an old face. Each face outside the core "
                    + "contains a mark absent from the old complex. Each mark is contained in its cap, "
                    + "all its incoming cofaces lie in that cap, and no cap contains another cap's mark. "
                    + "Each cap is connected by ambient face comparisons to every ambient face.")),
                Paragraph(Text("The old blue class is lower, lies in the old face poset, contains every old "
                    + "singleton and is categorical, as is its old complement. Extend blue by the new core "
                    + "faces with blue augmented traces. Blue contracts by adjoining the apex and then "
                    + "taking the trace. On red, raise each marked face to its cap. Caps with blue augmented "
                    + "traces give separate comparison components. All other new red images move down to "
                    + "their nonempty raw traces and then up to old red augmented traces.")),
                Paragraph(Text("Blue is lower and lies in the union. Blue and its complement in the union "
                    + "are both categorical, both restrict exactly to the old colour classes, "
                    + "and every singleton in the union is blue."))),
            DescribeRole.Theorem))));
}
