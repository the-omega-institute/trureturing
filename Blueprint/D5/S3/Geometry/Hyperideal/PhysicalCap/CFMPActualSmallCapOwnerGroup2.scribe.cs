using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPActualSmallCapOwnerGroup2Document : IScribeDocumentDefinition
{
    private static readonly Formula[] Data = [
        Eq(Call("ownerFloorWord",Num(0),Num(3),List(new int[] { 52, 56, 54, 73, 76, 65, 58 })),List(new int[] { 477, 477, 471, 471, 477, 477, 471, 471, 477, 477, 471, 445, 452, 477 })),
        Eq(Call("ownerFloorWord",Num(1),Num(2),List(new int[] { 0, 10, 29, 6, 19, 39 })),List(new int[] { 389, 508, 608, 610, 577, 576, 508, 515, 584, 584, 616, 517 })),
        Eq(Call("ownerFloorWord",Num(1),Num(2),List(new int[] { 1, 16, 2, 30, 38, 28, 22, 24, 5, 18, 32, 33, 12, 23, 34, 21, 26, 35, 3, 37, 7, 4, 31, 25, 8, 11, 36, 27, 15, 17, 13, 14, 9, 20 })),List(new int[] { 83, 99, 99, 83, 83, 100, 100, 100, 100, 100, 100, 98, 93, 94, 94, 94, 83, 83, 94, 93, 99, 99, 99, 100, 100, 100, 100, 100, 100, 100, 100, 98, 98, 98, 93, 94, 100, 98, 98, 100, 94, 93, 99, 100, 100, 99, 99, 100, 94, 94, 100, 98, 98, 98, 98, 100, 94, 93, 93, 93, 99, 98, 98, 100, 100, 99, 99, 83 })),
        Eq(Call("ownerFloorWord",Num(1),Num(2),List(new int[] { 40, 50, 69, 46, 59, 79 })),List(new int[] { 492, 492, 588, 581, 581, 588, 492, 492, 555, 555, 588, 588 })),
        Eq(Call("ownerFloorWord",Num(1),Num(2),List(new int[] { 41, 56, 42, 70, 78, 68, 62, 64, 45, 58, 72, 73, 52, 63, 74, 61, 66, 75, 43, 77, 47, 44, 71, 65, 48, 51, 76, 67, 55, 57, 53, 54, 49, 60 })),List(new int[] { 99, 98, 98, 98, 92, 93, 99, 99, 99, 99, 99, 99, 99, 99, 93, 93, 82, 82, 93, 92, 98, 98, 98, 99, 99, 99, 93, 93, 93, 93, 99, 99, 99, 99, 93, 93, 99, 99, 99, 99, 99, 98, 92, 93, 99, 98, 98, 99, 93, 93, 99, 99, 99, 99, 99, 99, 93, 92, 98, 98, 98, 99, 99, 99, 99, 98, 98, 99 }))
    ];

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact literal owner floor words for actual owner indices 10 through 14.",
        H("Actual small-cap owner word group 2"),
        Blocks(Describe.Lean(
            DescribeId.Create("actual-owner-group-2-words"),
            DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup2.actual_owner_group2_words"),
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
