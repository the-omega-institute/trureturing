using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class CubeSphereWedgeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/CubeSphereWedge";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(
            Module,
            "Based maps and homotopies for wedges of square quotients.",
            "cube-sphere-wedge",
            []),
        H("Based postcomposition"),
        Blocks(
            Node("postcompose", "postcompose", "Action on the second homotopy group",
                "Postcomposition preserves relative homotopies of square loops and commutes " +
                "pointwise with concatenation along a coordinate. The product formula uses " +
                "Mathlib's order, which places the second factor on the first half of the square.",
                DescribeRole.Definition)),
        H("Quotient descent"),
        Blocks(
            Node("wedge-maps", "descendWedge", "Maps from the wedge",
                "Maps that send all summand basepoints to one point descend through the " +
                "ordinary wedge quotient. Its distinguished class also handles the empty family.",
                DescribeRole.Definition),
            Node("wedge-homotopies", "descendWedgeHomotopy", "Homotopies of wedge maps",
                "The relative homotopies of the restrictions give paths with a common constant " +
                "value at the summand basepoints. Gluing in the compact-open path space and " +
                "evaluating gives a jointly continuous homotopy fixing the wedge point.",
                DescribeRole.Definition),
            Node("square-classes", "sphereHomotopyOfClass", "Homotopies from equal square classes",
                "Equality in the second homotopy group supplies a homotopy relative to the " +
                "square boundary. It descends to the square quotient with its boundary class fixed.",
                DescribeRole.Definition)),
        H("Integer matrices"),
        Blocks(
            Node("matrix-map", "matrixMap", "Realizing an integer matrix",
                "Each column gives a concatenation of summand loops with integer multiplicities. " +
                "Zero uses a constant, and negative multiplicity uses coordinate reflection. " +
                "The resulting square maps descend and glue to a based map of wedges.",
                DescribeRole.Definition),
            Node("matrix-composition", "matrixMap_comp_class", "The classes of a composite",
                "On each input summand the resulting class is the product of target summand " +
                "classes raised to the entries of the corresponding matrix product column.",
                DescribeRole.Theorem),
            Node("integer-basis", "matrixBasedEquivalence", "Two inverse homotopies",
                "For inverse matrices the identity columns give the identity class on every " +
                "summand in both composites. The descended homotopies fix the wedge point.",
                DescribeRole.Definition))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
