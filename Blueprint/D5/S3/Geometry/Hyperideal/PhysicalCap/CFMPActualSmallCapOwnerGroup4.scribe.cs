using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPActualSmallCapOwnerGroup4Document : IScribeDocumentDefinition
{
    private static readonly Formula[] Data = [
        Eq(Call("ownerFloorWord",Num(2),Num(3),List(new int[] { 0, 5, 6 })),List(new int[] { 961, 1015, 1194, 1150, 1137, 1137 })),
        Eq(Call("ownerFloorWord",Num(2),Num(3),List(new int[] { 1, 27, 11, 12, 14, 26, 28, 34, 33, 31, 23, 35, 21, 8, 38, 24, 4, 16, 10, 3, 2, 9, 39, 30, 20, 18, 25, 15, 37, 36, 13, 32 })),List(new int[] { 106, 106, 105, 105, 106, 106, 103, 103, 102, 102, 105, 105, 106, 106, 106, 106, 102, 102, 106, 106, 106, 100, 99, 105, 106, 100, 100, 106, 106, 100, 100, 106, 87, 87, 102, 97, 100, 105, 87, 87, 105, 105, 106, 101, 101, 106, 106, 106, 105, 99, 98, 103, 102, 96, 100, 106, 105, 105, 102, 102, 105, 105, 105, 105 })),
        Eq(Call("ownerFloorWord",Num(2),Num(3),List(new int[] { 7, 19, 22, 29, 17 })),List(new int[] { 676, 646, 646, 676, 666, 638, 639, 668, 668, 668 })),
        Eq(Call("ownerFloorWord",Num(2),Num(3),List(new int[] { 40, 45, 46 })),List(new int[] { 970, 1017, 1181, 1142, 1142, 1142 })),
        Eq(Call("ownerFloorWord",Num(2),Num(3),List(new int[] { 41, 67, 51, 52, 54, 66, 68, 74, 73, 71, 63, 75, 61, 48, 78, 64, 44, 56, 50, 43, 42, 49, 79, 70, 60, 58, 65, 55, 77, 62, 69, 57, 47, 59, 76, 53, 72 })),List(new int[] { 92, 92, 92, 92, 92, 92, 89, 89, 89, 89, 92, 92, 92, 87, 87, 92, 88, 88, 92, 87, 87, 87, 87, 92, 92, 87, 87, 92, 92, 87, 87, 87, 72, 76, 88, 84, 88, 92, 76, 72, 85, 91, 92, 88, 88, 92, 92, 92, 91, 86, 85, 89, 88, 83, 87, 92, 92, 92, 92, 88, 87, 91, 91, 91, 92, 84, 84, 92, 89, 89, 91, 91, 91, 91 }))
    ];

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact literal owner floor words for actual owner indices 20 through 24.",
        H("Actual small-cap owner word group 4"),
        Blocks(Describe.Lean(
            DescribeId.Create("actual-owner-group-4-words"),
            DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup4.actual_owner_group4_words"),
            H("Five complete literal actual owner floor words"),
            StatementSource.FromAuthor(F.Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For each specified actual orbit row, ownerFloorWord traverses t and the paired faceMove b t, reconstructs the actual cap word, and verifies the entire indexed endpoint word before accepting a positive integer floor. Each list of actual indices is split into small exact decidable private checks and recombined without dropping occurrences. The displayed equalities are exact finite computations, not global co-volume existence."))),
            DescribeRole.Theorem))));
    private static Formula Statement() => Data
        .Aggregate((a,b)=>new Formula.Logic(a,FormulaLogicOperator.And,b));
    private static Formula List(int[] values)=>Call("List",values.Select(v=>(Formula)Num(v)).ToArray());
    private static Formula Num(int value) => F.D(value.ToString(System.Globalization.CultureInfo.InvariantCulture).Select(c => (byte)(c - '0')).ToArray());
    private static Formula Call(string n,params Formula[] a)=>new Formula.Apply(F.Id(n),[..a]);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
}
