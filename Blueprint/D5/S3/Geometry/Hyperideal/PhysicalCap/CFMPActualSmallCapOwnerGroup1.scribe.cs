using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPActualSmallCapOwnerGroup1Document : IScribeDocumentDefinition
{
    private static readonly Formula[] Data = [
        Eq(Call("ownerFloorWord",Num(0),Num(2),List(new int[] { 48, 64, 75, 55, 58 })),List(new int[] { 663, 663, 663, 663, 663, 663, 663, 645, 645, 663 })),
        Eq(Call("ownerFloorWord",Num(0),Num(3),List(new int[] { 0, 3, 4 })),List(new int[] { 841, 1052, 1223, 1223, 1211, 1045 })),
        Eq(Call("ownerFloorWord",Num(0),Num(3),List(new int[] { 1, 29, 41, 69, 45, 66, 72, 50, 47, 74, 61, 64, 59, 62, 60, 48, 51, 57, 78, 75, 67, 79, 71, 42, 77, 46, 70, 68, 63, 55, 53, 49, 5, 26, 32, 10, 7, 34, 21, 24, 19, 6, 30, 2, 37, 22, 20, 8, 11, 17, 38, 35, 27, 39, 31, 28, 23, 15, 13, 9 })),List(new int[] { 47, 57, 53, 53, 57, 57, 56, 56, 47, 47, 57, 57, 56, 56, 57, 57, 57, 53, 53, 57, 57, 54, 54, 53, 53, 57, 57, 57, 56, 53, 54, 57, 57, 57, 56, 56, 57, 54, 54, 57, 57, 57, 57, 57, 57, 53, 53, 56, 57, 57, 47, 47, 57, 57, 57, 53, 53, 54, 54, 57, 56, 56, 57, 57, 47, 47, 56, 56, 56, 56, 56, 56, 53, 53, 57, 57, 57, 53, 53, 57, 53, 53, 46, 46, 57, 47, 46, 56, 56, 56, 53, 53, 56, 53, 53, 57, 57, 57, 53, 53, 57, 53, 52, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 53, 53, 57, 56, 56, 57, 47 })),
        Eq(Call("ownerFloorWord",Num(0),Num(3),List(new int[] { 12, 16, 14, 33, 36, 25, 18 })),List(new int[] { 479, 479, 473, 473, 472, 472, 473, 473, 472, 472, 473, 448, 453, 479 })),
        Eq(Call("ownerFloorWord",Num(0),Num(3),List(new int[] { 40, 43, 44 })),List(new int[] { 1012, 1012, 1176, 1121, 1109, 1164 }))
    ];

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact literal owner floor words for actual owner indices 5 through 9.",
        H("Actual small-cap owner word group 1"),
        Blocks(Describe.Lean(
            DescribeId.Create("actual-owner-group-1-words"),
            DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup1.actual_owner_group1_words"),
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
