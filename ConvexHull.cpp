/***********************************************************************

          ПОСТРОЕНИЕ ВЫПУКЛОЙ ОБОЛОЧКИ КОНЕЧНОГО МНОЖЕСТВА
                  ТОЧЕК В ТРЕХМЕРНОМ ПРОСТРАНСТВЕ

***********************************************************************/

#include <iostream>
#include <vector>
#include <fstream>
#include <algorithm>
#include <math.h>
#include <locale.h>
#include <typeinfo>
#include <locale.h>

const double EPSILON = 1e-10;

struct point
{
    int x, y, z;
    bool operator<(const point &p)const
    {
        return (x<p.x) || (x==p.x && y<p.y) || (x==p.x && y==p.y && z<p.z);
    }
};

struct plane
{
    float A, B, C, D;
    int sign;
    bool operator<(const plane &p)const
    {
        return (A < p.A) || (A==p.A && B<p.B) ||
        (A==p.A && B==p.B && C<p.C) || (A==p.A && B==p.B && C==p.C && D<p.D);
    }
};

// Структура, используемая в задании B2:
// одно поле - имя точки, второе - координаты
struct name_point
{
    std::string name;
    struct point point_;
};


// Функция, реализующая нахождение определителя
float determinant(float a[3][3])
{
    float det = 1.0;
    for (int i=0; i<3; ++i)
    {
        int p = i;
        for (int j=i+1; j<3; ++j)
        {
            if (fabs(a[j][i]) > fabs(a[p][i]))
            {
                p = j;
            }
        }
        if (p != i)
        {
            std::swap(a[i], a[p]);
            det *= -1;
        }
        if (a[i][i] == 0)
        {
            return 0;
        }
        det *= a[i][i];
        for (int j=i+1; j<3; j++)
        {
            float f = a[j][i]/a[i][i];
            for (int k=i+1; k<3; k++)
            {
                a[j][k] -= f * a[i][k];
            }
        }
    }
    return det;
}


// Функция, реализующая нахождение уравнения плоскости, проходящей через 3 точки
void get_the_equation_of_the_plane(struct point Q, struct point W, struct point E,
                                   struct plane* tmp)
{
    float a1, b1, c1, a2, b2, c2;
    // Найдем координаты направляющих векторов
    a1 = W.x - Q.x;
    b1 = W.y - Q.y;
    c1 = W.z - Q.z;
    a2 = E.x - Q.x;
    b2 = E.y - Q.y;
    c2 = E.z - Q.z;
    // Найдем отношения направления векторов нормали
    (tmp->A) = b1*c2 - b2*c1;
    (tmp->B) = a2*c1 - a1*c2;
    (tmp->C) = a1*b2 - b1*a2;
    (tmp->D) = -((tmp->A) * Q.x + (tmp->B)*Q.y + (tmp->C)*Q.z);
    // Рассматриваем крайний случай: D = -0
    if (tmp->D == -0)
    {
        if ((tmp->A) != 0)
        {
            tmp->A *= -1;
        }
        if ((tmp->B) != 0)
        {
            tmp->B *= -1;
        }
        if ((tmp->C) != 0)
        {
            tmp->C *= -1;
        }
        tmp->D *= -1;
    }
}


// Функция, реализующая построение многогранника, как множество
// решений системы линейных неравенств (граней многогранника)
void build_a_polyhedron(int number_of_vertex,
                        std::vector <struct point> points,
                        std::vector <struct plane> &equation_of_the_plane)
{
    float tmp_det[3][3];
    struct point Q, W, E, R;
    struct plane tmp_plane, tmp;

    for (int i=0; i<number_of_vertex; ++i)
    {
        Q = points[i];
        for (int j=0; j<number_of_vertex; ++j)
        {
            W = points[j];
            for (int k=0; k<number_of_vertex; ++k)
            {
                E = points[k];

                // Посчитаем определитель матрицы,
                // в которой записаны координаты двух направляющих векторов.
                tmp_det[0][0] = W.x - Q.x;
                tmp_det[0][1] = W.y - Q.y;
                tmp_det[0][2] = W.z - Q.z;

                tmp_det[1][0] = E.x - Q.x;
                tmp_det[1][1] = E.y - Q.y;
                tmp_det[1][2] = E.z - Q.z;

                tmp_det[2][0] = 1;
                tmp_det[2][1] = 1;
                tmp_det[2][2] = 1;

                float det = determinant(tmp_det);

                // Определитель != 0 ==> точки (Q, W, E) не лежат на одной прямой
                if (det != 0)
                {
                    //std::cout << Q.x << " " <<
                    //Q.y << " " << Q.z << "\n";
                    //std::cout << W.x << " " <<
                    //W.y << " " << W.z << "\n";
                    //std::cout << E.x << " " <<
                    //E.y << " " << E.z << "\n";
                    //std::cout << "-----------\n";

                    // Строим уравнение плоскости, проходящей через 3 точки
                    get_the_equation_of_the_plane(Q, W, E, &tmp_plane);

                    // Возможен случай, когда A = B = C = D == 0, в таком случае
                    // невозможно построить плоскость через точки Q, W, E
                    if (!(((tmp_plane.A==0)&& (tmp_plane.B==0) && (tmp_plane.C==0)
                         && (tmp_plane.D == 0))))
                    {
                        // Определяем положение точек относительно плоскости
                        // (все они должны лежать в этой плоскости)
                        // и знак неравенства <= или >=
                        int cnt_p=0, cnt_n=0, result=0, z=0;
                        for (int r=0; r<number_of_vertex; ++r)
                        {
                            if ((r!=i) && (r!=j) && (r!=k))
                            {
                                R = points[r];
                                result = (tmp_plane.A * R.x) + (tmp_plane.B * R.y)
                                + (tmp_plane.C * R.z) + (tmp_plane.D);

                                if (result <= 0)
                                    cnt_n++;
                                else
                                    cnt_p++;

                            }
                        }
                        // Определим знак неравенства
                        if (cnt_n == number_of_vertex-3)
                        {
                            z = -1; // <=
                        }
                        if (cnt_p == number_of_vertex-3)
                        {
                            z = 1; // >=
                        }
                        tmp_plane.sign = z;

                        // Проверим, была ли добавлена рассматриваемая плоскость ранее
                        // (чтобы система не содержала линейно зависимых неравенствах)
                        if ((z==1) || (z==-1))
                        {
                            int cnt=0, flag=1, result=0;
                            for (int r=0; r<equation_of_the_plane.size(); ++r)
                            {
                                cnt = result = 0;
                                tmp = equation_of_the_plane[r];
                                // Подставляем координаты точки Q в уравнение плоскости
                                result = tmp.A * Q.x + tmp.B * Q.y + tmp.C * Q.z + tmp.D;
                                if (result == 0)
                                    cnt++;
                                // Подставляем координаты точки W в уравнение плоскости
                                result = tmp.A * W.x + tmp.B * W.y + tmp.C * W.z + tmp.D;
                                if (result == 0)
                                    cnt++;
                                // Подставляем координаты точки E в уравнение плоскости
                                result = tmp.A * E.x + tmp.B * E.y + tmp.C * E.z + tmp.D;
                                if (result == 0)
                                    cnt++;
                                // Все три точки лежат в плоскости ==> плоскость уже рассмотрена
                                if (cnt == 3)
                                {
                                    flag = 0;
                                    break;
                                }
                            }
                            // Добавляем плоскость, если она не была добавлена ранее
                            if (flag)
                            {
                                //std::cout << tmp_plane.A << " " << tmp_plane.B << " "
                                //<< tmp_plane.C << " " <<tmp_plane.D << "\n";
                                //std::cout << z << "\n---------\n";
                                equation_of_the_plane.push_back(tmp_plane);
                            }
                        }

                    }

                }
            }
        }
    }
}


// Функция, реализующая вывод системы неравенств
void output_inequalities(std::vector<struct plane> equation_of_the_plane)
{
    struct plane current_plane;
    int i; float A, B, C, D;

    // Вывод системы неравенств
    std::cout << "\nNumber of faces: " << equation_of_the_plane.size() << "\n";
    for (i=0; i<equation_of_the_plane.size(); ++i)
    {
        current_plane = equation_of_the_plane[i];

        //std::cout << current_plane.A << " " << current_plane.B << " "
        //<< current_plane.C << " " << current_plane.D << "\n";

        A = current_plane.A;
        B = current_plane.B;
        C = current_plane.C;
        D = current_plane.D;

        // Если неравенство было со знаком >=, то меняем знак на противоположный
        // чтобы получить нервенство со знаком <=
        if (current_plane.sign == 1)
        {
            A = -A;
            B = -B;
            C = -C;
            D = -D;
        }

        if (A != 0)
        {
            if (A != 1 && A != -1)
                std::cout << A;
            if (A == -1)
                std::cout << "-";
            std::cout << "x";
        }
        if (B != 0)
        {
            if (A != 0)
            {
                if (B > 0)
                    std::cout << " + ";
                if (B < 0)
                    std::cout << " - ";
            }
            if (B != -1 && B != 1)
                std::cout << std::fabs(B);
            if ((B == -1) && (A == 0))
                std::cout << "-";
            std::cout << "y";
        }
        if (C != 0)
        {
            if (B != 0)
            {
                if (C > 0)
                {
                    std::cout << " + ";
                }
                if (C < 0)
                {
                    std::cout << " - ";
                }
            }
            if ((C != -1) && (C != 1))
                std::cout << std::fabs(C);
            if ((C == -1) && (B == 0))
                std::cout << "-";
            std::cout << "z";
        }
        // Выведем неравенства со знаком <=
        if (!((A == 0) && (B == 0) && (C == 0)))
        {

                std::cout << " <= ";
                if (D != 0)
                {
                    D *= -1;
                    std::cout << D;
                }
                else
                    std::cout << D;
        }
        std::cout << "\n";
    }
}




// Функция, реализующая поиск вершин многранника
void vertex_search(std::vector<struct plane> planes, int count_of_planes, std::vector <struct point> &points)
{
    int x,y,z,k, cnt_s=0, cnt_n=0, numb, flag=0;
    struct plane plane1, plane2, plane3,p;
    struct point tmp, q;
    float A, B, C, D;

    // Перебираем по три уравнения, задающихплоскости, решаем систему уравнений,
    // методом Крамера находим координаты точек пересечения трех рассматриваемых плоскостей
    for (x=0; x<count_of_planes; x++)
    {
        plane1 = planes[x];

        for (y=x+1; y<count_of_planes; y++)
        {
            plane2 = planes[y];


            for (z=y+1; z<count_of_planes;z++)
            {
                plane3 = planes[z];


                float det1[3][3], det2[3][3], z1, z2, c1, c2, c3, cnt = 0;



                det1[0][0] = plane1.D;
                det1[0][1] = plane2.D;
                det1[0][2] = plane3.D;
                det1[1][0] = plane1.B;
                det1[1][1] = plane2.B;
                det1[1][2] = plane3.B;
                det1[2][0] = plane1.C;
                det1[2][1] = plane2.C;
                det1[2][2] = plane3.C;

                z1 = determinant(det1);

                det2[0][0] = plane1.A;
                det2[0][1] = plane2.A;
                det2[0][2] = plane3.A;
                det2[1][0] = plane1.B;
                det2[1][1] = plane2.B;
                det2[1][2] = plane3.B;
                det2[2][0] = plane1.C;
                det2[2][1] = plane2.C;
                det2[2][2] = plane3.C;

                z2 = determinant(det2);

                if (z2 != 0)
                {
                    c1 = z1 / z2;
                    cnt++;
                }


                det1[0][0] = plane1.A;
                det1[0][1] = plane2.A;
                det1[0][2] = plane3.A;
                det1[1][0] = plane1.D;
                det1[1][1] = plane2.D;
                det1[1][2] = plane3.D;
                det1[2][0] = plane1.C;
                det1[2][1] = plane2.C;
                det1[2][2] = plane3.C;

                z1 = determinant(det1);

                c2 = z1 / z2;

                if (z2 != 0)
                {
                    c2 = z1 / z2;
                    cnt++;
                }

                det1[0][0] = plane1.A;
                det1[0][1] = plane2.A;
                det1[0][2] = plane3.A;
                det1[1][0] = plane1.B;
                det1[1][1] = plane2.B;
                det1[1][2] = plane3.B;
                det1[2][0] = plane1.D;
                det1[2][1] = plane2.D;
                det1[2][2] = plane3.D;

                z1 = determinant(det1);

                if (z2 != 0)
                {
                    c3 = z1 / z2;
                    cnt++;
                }

                if  (cnt == 3)
                {
                    // Проверяем, если точка не удовлетворяет хотя бы одному неравенству из системы,
                    // то изменяем её координаты на противоположные

                    int flag1 = 0;

                    int j = 0;

                    for (j=0; j<planes.size(); ++j)
                    {
                        struct plane tmp_plane = planes[j];

                        if (tmp_plane.sign == 1)
                        {
                            if (!((((tmp_plane.A) * c1) + ((tmp_plane.B) * c2) + ((tmp_plane.C) * c3)) >= (-(tmp_plane.D))))
                            {
                                flag1 = 1;
                                break;
                            }
                        }

                        if (tmp_plane.sign == -1)
                        {
                            if (!(((((tmp_plane.A) * c1) + ((tmp_plane.B) * c2) + ((tmp_plane.C) * c3)) <= (-(tmp_plane.D)))))
                            {
                                flag1 = 1;
                                break;
                            }
                        }
                    }

                    if (flag1 == 1)
                    {
                        c1 = -c1;
                        c2 = -c2;
                        c3 = -c3;
                    }

                    // Проверяем, была ли точка добавлена раннее

                    int flag3 = 1;

                    for (int j=0; j<points.size(); ++j)
                    {
                        struct point tmp_point = points[j];
                        if (((tmp_point.x) == (c1)) && ((tmp_point.y) == (c2)) && ((tmp_point.z) == (c3)))
                        {
                            flag3 = 0;
                            break;
                        }
                    }

                    struct point tmp_point;

                    tmp_point.x = c1;
                    tmp_point.y = c2;
                    tmp_point.z = c3;

                    //std::cout << "\n\nx,y,z = " << c1 << " " << c2 << " " << c3 << "\n\n\n";

                    // Проверяем, удовлетворяет ли полученная точка всем неравенствам

                    float res;
                    int flag2 = 1;
                    for (j=0; j<planes.size(); ++j)
                    {
                        struct plane tmp_plane = planes[j];
                        A = tmp_plane.A;
                        B = tmp_plane.B;
                        C = tmp_plane.C;
                        D = tmp_plane.D;

                        if (tmp_plane.sign == -1)
                        {
                            D *= -1;
                        }
                        else
                        {
                            A *= -1;
                            B *= -1;
                            C *= -1;
                        }

                        res = A*c1 + B*c2 + C*c3;
                        //std::cout << "A, B, C, D = " << A << " " << B << " " << C << " " << D << "\n";
                        //std::cout << "A*x + B*y + C*z = " << res << "\n";
                        if (((tmp_plane.sign == -1) && (res > D)) || ((tmp_plane.sign == 1) && (res < D)))
                        {
                            flag2 = 0;
                            //std::cout << "z-z\n";
                            break;
                        }

                    }

                    //std::cout << "fl2" << flag2 << "\n";


                    if (flag3 && flag2)
                    {

                        points.push_back(tmp_point);
                    }

                }

            }

        }

    }


}


// Функция, реализующая вывод вершин многогранника
void output_vertices(std::vector <struct point> points, std::vector<struct name_point> &vertices)
{
    int n, pos = 0, i,j, k;
    struct point point_; std::string a;
    struct name_point tmp_point;
    char alf[]{'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K',
    'L', 'M', 'N', 'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X', 'Y', 'Z'};

    n = points.size();
    k = -1;

    std::cout << "\nNumber of vertices: " << n << "\n";
    // Для каждой точки формируем имя (добавляя номер,
    // если точек будет более 26)
    for (i=0; i<n; ++i)
    {
        point_ = points[i];
        if (k != -1)
        {
            a = alf[pos] + (char)k;
            std::cout << a << ": ";
        }
        else
        {
            a = alf[pos];
            std::cout << a << ": ";
        }
        std::cout << point_.x << " " << point_.y << " " << point_.z << "\n";

        // Добавляем точку в вектор, содержащий название точки и её координату
        tmp_point.name = a;
        tmp_point.point_ = points[i];
        vertices.push_back(tmp_point);

        pos++;
        if (pos == 26)
        {
            pos = 0;
            k++;
        }
    }
}


// Функция, реализующая построение графа и вывод двумя способами (задание B2)
void graph_construction_and_output(std::vector <struct plane> planes,
                                   std::vector<struct name_point> vertices)
{
    // Получим вектор векторов, в котором позиция i - означает номер плоскости,
    // а по позиции можно получить все координаты верщин, принадлежащих этой плоскости

    std::vector<std::vector<std::string>> vertices_of_the_plane(planes.size());
    std::vector<std::vector<int>> adjacency_matrix(vertices.size(),
                                std::vector <int>(vertices.size()));
    struct name_point tmp_point;
    std::string point_1, point_2;
    struct plane tmp_plane;
    float A, B, C, D;
    int p1, p2;

    // Для каждой плоскости получим набор точек, которые ей принадлежат

    for (int i=0; i<planes.size(); ++i)
    {
        tmp_plane = planes[i];
        A = tmp_plane.A;
        B = tmp_plane.B;
        C = tmp_plane.C;
        D = tmp_plane.D;
        if (D != 0)
            D = -D;
        //std::cout << A << " " << B << " " << C << " " << D << "\n";
        for (int j=0; j<vertices.size(); ++j)
        {
            tmp_point = vertices[j];
            int result = (tmp_point.point_.x * tmp_plane.A) +
            (tmp_point.point_.y * tmp_plane.B) + (tmp_point.point_.z * tmp_plane.C);
            // Выполняется равенство ==> точка принадлежит плоскости
            if (result == D)
            {
                vertices_of_the_plane[i].push_back(tmp_point.name);
            }
        }
    }

    // Создание матрицы смежности
    for (int i=0; i<vertices_of_the_plane.size(); ++i)
    {
        // Две точки принадлежат ребрам ==> отмечаем в матрице смежности 1
        for (int pos_1=0; pos_1<vertices_of_the_plane[i].size(); ++pos_1)
        {
            point_1 = vertices_of_the_plane[i][pos_1];
            // Поиск позиции первой точки в матрице
            for (int j=0; j<vertices.size(); ++j)
            {
                tmp_point = vertices[j];
                if (tmp_point.name == point_1)
                {
                    p1 = j;
                    break;
                }
            }
            for (int pos_2=pos_1+1; pos_2<vertices_of_the_plane[i].size(); ++pos_2)
            {
                point_2 = vertices_of_the_plane[i][pos_2];
                // Поиск позиции второй точки в матрице
                for (int j=0; j<vertices.size(); ++j)
                {
                    tmp_point = vertices[j];
                    if (tmp_point.name == point_2)
                    {
                        p2 = j;
                        break;
                    }
                }
                // Отмечаем между вершинами 1
                adjacency_matrix[p1][p2] = 1;
                adjacency_matrix[p2][p1] = 1;
            }
        }
    }

    // Вывод матрицы смежности
    std::cout << "\nAdjacency matrix\n";
    for (int i=0; i<vertices.size(); ++i)
    {
        tmp_point = vertices[i];
        std::cout << " " << tmp_point.name;
    }
    std::cout << "\n";
    for (int i=0; i<adjacency_matrix.size(); ++i)
    {
        tmp_point = vertices[i];
        std::cout << tmp_point.name << " ";
        for (int j=0; j<adjacency_matrix.size(); ++j)
        {
            std::cout << adjacency_matrix[i][j] << " ";
        }
        std::cout << "\n";
    }
    std::cout << "\n";

    // Вывод графа во втором виде
    for (int i=0; i < vertices_of_the_plane.size(); ++i)
    {
        // Выводим уравнение
        std::cout << "Face: ";
        A = planes[i].A;
        B = planes[i].B;
        C = planes[i].C;
        D = planes[i].D;

        // Если неравенство со знаком >=, меняем знак на противоположный
        // чтобы получить неравенство со знаком <=
        if (planes[i].sign == 1)
        {
            A = -A;
            B = -B;
            C = -C;
            D = -D;
        }

        if (A != 0)
        {
            if (A != 1 && A != -1)
                std::cout << A;
            if (A == -1)
                std::cout << "-";
            std::cout << "x";
        }
        if (B != 0)
        {
            if (A != 0)
            {
                if (B > 0)
                    std::cout << " + ";
                if (B < 0)
                    std::cout << " - ";
            }
            if (B != -1 && B != 1)
                std::cout << std::fabs(B);
            if ((B == -1) && (A == 0))
                std::cout << "-";
            std::cout << "y";

        }
        if (C != 0)
        {
            if (B != 0)
            {
                if (C > 0)
                {
                    std::cout << " + ";
                }
                if (C < 0)
                {
                    std::cout << " - ";
                }
            }
            if ((C != -1) && (C != 1))
                std::cout << std::fabs(C);
            if ((C == -1) && (B == 0))
                std::cout << "-";
            std::cout << "z";
        }
        // Вывод неравенства со знаком <=
        if (!((A == 0) && (B == 0) && (C == 0)))
        {
                std::cout << " <= ";
                if (D != 0)
                {
                    D *= -1;
                    std::cout << D;
                }
                else
                    std::cout << D;
        }
        std::cout << "\n";

        // Выводим точки, принадлежащие плоскости
        if (vertices_of_the_plane[i].size() != 0)
            std::cout << "Vertices: ";
        for (int j=0; j < vertices_of_the_plane[i].size(); ++j)
        {
            std::cout << vertices_of_the_plane[i][j];
            if (j != (vertices_of_the_plane[i].size() - 1))
                std::cout << ", ";
            else
                std::cout << "\n";
        }

        // Выведем рёбра, принадлежащие плоскости
        if (vertices_of_the_plane[i].size() > 1)
        {
            std::cout << "Edges: ";
        }
        for (int j=0; j<vertices_of_the_plane[i].size(); ++j)
        {
            if ((j != 0) && (j+1 != vertices_of_the_plane.size()) && (
                j != vertices_of_the_plane[i].size()-1))
            {
                std::cout << ", ";
            }
            for (int k=j+1; k<vertices_of_the_plane[i].size(); ++k)
            {
                std::cout << vertices_of_the_plane[i][j] <<
                vertices_of_the_plane[i][k];
                if (k != (vertices_of_the_plane[i].size()-1))
                {
                    std::cout << ", ";
                }
            }
        }
        std::cout << "\n";
    }
}


// Функция, реализующая определение пересекаются многранники или нет
void collision_detection(std::vector<struct name_point> vertices_1,
                         std::vector<struct name_point> vertices_2)
{
        bool flag = false;
        struct name_point tmp_1, tmp_2;
        struct point point_1, point_2;
        float x1, y1, z1, x2, y2, z2;

        // Если A - B = (0,0,0) - многогранники пересекаются
        for (int i=0; i<vertices_1.size(); ++i)
        {
            tmp_1 = vertices_1[i];
            point_1 = tmp_1.point_;
            x1 = point_1.x;
            y1 = point_1.y;
            z1 = point_1.z;
            if (flag)
                break;
            for (int j=0; j<vertices_2.size(); ++j)
            {
                tmp_2 = vertices_2[j];
                point_2 = tmp_2.point_;
                x2 = point_2.x;
                y2 = point_2.y;
                z2 = point_2.z;

                if ((fabs((x1 - x2)) == 0) && ((fabs(y1 - y2)) == 0) && ((fabs(z1 - z2)) == 0))
                {
                    flag = true;
                    break;
                }

            }
        }

        if (flag == false)
        {
            // Если B - A = (0,0,0) - многранники пересекаются
            for (int i=0; i<vertices_2.size(); ++i)
            {
                tmp_1 = vertices_2[i];
                point_1 = tmp_1.point_;
                x1 = point_1.x;
                y1 = point_1.y;
                z1 = point_1.z;
                if (flag)
                    break;
                for (int j=0; j<vertices_1.size(); ++j)
                {
                    tmp_2 = vertices_1[j];
                    point_2 = tmp_2.point_;
                    x2 = point_2.x;
                    y2 = point_2.y;
                    z2 = point_2.z;

                    if ((fabs((x1 - x2)) == 0) && ((fabs(y1 - y2)) == 0) && ((fabs(z1 - z2)) == 0))
                    {
                        flag = true;
                        break;
                    }

                }
            }
        }

        // Подаем на выход сообщение об обнаруженной коллизии
        if (flag)
        {
            std::cout << "\nThe polygons intersect\n";
        }
        else
        {
            std::cout << "\nThe polygons do not intersect\n";
        }
}


int main(int argc, char* argv[])
{
    char buff, buff1, buff2;
    std::vector <struct point> points, points1, points2, vertices1, vertices2, vertices;
    int number_of_vertex, number_of_vertex1, number_of_vertex2,
    number_of_planes, number_of_planes1, number_of_planes2;
    struct point current_point; struct plane current_plane;
    std::vector <struct plane> equation_of_the_plane, equation_of_the_plane1, equation_of_the_plane2;
    std::vector <struct plane> planes, planes1, planes2;
    float A, B, C, D;
    std::vector<struct name_point> vertices_and_name, vertices_and_name1, vertices_and_name2;

    setlocale(0, "");

    // Пользователь не ввёл имя файла ==> ввод с консоли
    if (argc <= 1)
    {
        // Считаем формат
        std::cin >> buff;

        // (формат V) - множество точек
        if (buff == 'V')
        {
            // Считаем количество точек, координаты,
            // запишем их в вектор
            std::cin >> number_of_vertex;
            for (int i=0; i<number_of_vertex; ++i)
            {
                std::cin >> current_point.x;
                std::cin >> current_point.y;
                std::cin >> current_point.z;
                points.push_back(current_point);
            }
        }

        // (формат H) - система неравенств
        if (buff == 'H')
        {
            // Считаем количество плоскостей, запишем коэффициенты
            // A, B, C, D в вектор
            std::cin >> number_of_planes;
            for (int i=0; i<number_of_planes; ++i)
            {
                std::cin >> A >> B >> C >> D;
                current_plane.A = A;
                current_plane.B = B;
                current_plane.C = C;
                current_plane.D = D;
                if (D != 0)
                {
                    current_plane.D = -D;
                }
                current_plane.sign = -1;
                planes.push_back(current_plane);
            }
        }
    }
    // Пользователь ввёл имя файла
    else if (argc == 2)
    {
        std::ifstream fin;
        fin.open(argv[1]);

        // Считаем формат файла
        fin >> buff;

        // Формат V - множество точек
        if (buff == 'V')
        {
            // Считаем количество точек, координаты,
            // запишем их в вектор
            fin >> number_of_vertex;
            for (int i=0; i<number_of_vertex; ++i)
            {
                fin >> current_point.x;
                fin >> current_point.y;
                fin >> current_point.z;
                points.push_back(current_point);
            }
        }

        // (формат H) - система неравенств
        if (buff == 'H')
        {
            // Считаем количество плоскостей, запишем коэффициенты
            // A, B, C, D в вектор
            fin >> number_of_planes;
            for (int i=0; i<number_of_planes; ++i)
            {
                fin >> A >> B >> C >> D;
                current_plane.A = A;
                current_plane.B = B;
                current_plane.C = C;
                current_plane.D = D;
                if (D != 0)
                {
                    current_plane.D = -D;
                }
                current_plane.sign = 1;
                planes.push_back(current_plane);
            }
        }

        // Закрываем файл
        fin.close();
    }
    // Пользователь ввёл имена двух файлов
    else
    {
        std::ifstream fin;

        // Открываем первый файл
        fin.open(argv[1]);
        // Считаем формат файла
        fin >> buff1;
        // Формат V - множество точек
        if (buff1 == 'V')
        {
            // Считаем количество точек, координаты,
            // запишем их в вектор
            fin >> number_of_vertex1;
            for (int i=0; i<number_of_vertex1; ++i)
            {
                fin >> current_point.x;
                fin >> current_point.y;
                fin >> current_point.z;
                points1.push_back(current_point);
            }
        }
        // (формат H) - система неравенств
        if (buff1 == 'H')
        {
            // Считаем количество плоскостей, запишем коэффициенты
            // A, B, C, D в вектор
            fin >> number_of_planes1;
            for (int i=0; i<number_of_planes1; ++i)
            {
                fin >> A >> B >> C >> D;
                current_plane.A = A;
                current_plane.B = B;
                current_plane.C = C;
                current_plane.D = D;
                if (D != 0)
                {
                    current_plane.D = -D;
                }
                current_plane.sign = 1;
                planes1.push_back(current_plane);
            }
        }
        // Закрываем файл
        fin.close();

        // Открываем второй файл
        fin.open(argv[2]);
        // Считаем формат файла
        fin >> buff2;
        // Формат V - множество точек
        if (buff2 == 'V')
        {
            // Считаем количество точек, координаты,
            // запишем их в вектор
            fin >> number_of_vertex2;
            for (int i=0; i<number_of_vertex2; ++i)
            {
                fin >> current_point.x;
                fin >> current_point.y;
                fin >> current_point.z;
                points2.push_back(current_point);
            }
        }
        // (формат H) - система неравенств
        if (buff2 == 'H')
        {
            // Считаем количество плоскостей, запишем коэффициенты
            // A, B, C, D в вектор
            fin >> number_of_planes2;
            for (int i=0; i<number_of_planes2; ++i)
            {
                fin >> A >> B >> C >> D;
                current_plane.A = A;
                current_plane.B = B;
                current_plane.C = C;
                current_plane.D = D;
                if (D != 0)
                {
                    current_plane.D = -D;
                }
                current_plane.sign = 1;
                planes2.push_back(current_plane);
            }
        }
        // Закрываем файл
        fin.close();
    }


    // Рассматриваем случай, когда пользователь не указал имя файла
    // (ввод с консоли), или файл один
    if (argc <= 2)
    {
        // На вход подано множество точек
        if (buff == 'V')
        {
            // Выводим координаты считанных точек в поток
            std::cout << "\nCoordinates of the points:\n";
            for (int i=0; i<number_of_vertex; ++i)
            {
                current_point = points[i];
                std::cout << current_point.x << " " <<
                current_point.y << " " << current_point.z << "\n";
            }
            std::cout << "\n";

            // Строим выпуклую оболочку
            build_a_polyhedron(number_of_vertex, points, equation_of_the_plane);
            // Проверяем случай, когда в системе менее 4 неравенств
            // (в многраннике не может быть менее 4 граней)
            if (equation_of_the_plane.size() < 4)
            {
                std::cout << "There are less than 4 inequalities in the system\n";
                return 0;
            }
            // Выводим систему неравенств
            output_inequalities(equation_of_the_plane);

            // Учитываю знак: если неравенство было со знаком >=, то меняю
            // коэффициенты на противоположный, чтобы получить неравенство вида <=
            std::vector <struct plane> equation_of_the_plane_tmp(equation_of_the_plane.size());
            for (int i=0; i<equation_of_the_plane.size(); ++i)
            {
               struct plane plane_tmp = equation_of_the_plane[i];
               if (plane_tmp.sign == 1)
               {
                   plane_tmp.A = -1*plane_tmp.A;
                   plane_tmp.B = -1*plane_tmp.B;
                   plane_tmp.C = -1*plane_tmp.C;
                   plane_tmp.D = -1*plane_tmp.D;
               }
               equation_of_the_plane_tmp[i] = plane_tmp;
            }

            // Находим вершины многранника (задание B1)
            vertex_search(equation_of_the_plane_tmp, equation_of_the_plane_tmp.size(), vertices);
            // Выводим вершины многранника в поток
            output_vertices(vertices, vertices_and_name);
            // Построим полиэдральный граф двумя способами
            graph_construction_and_output(equation_of_the_plane, vertices_and_name);
        }

        // На вход подана система неравенств
        if (buff == 'H')
        {
            // Выводим её в поток форматированном виде
            output_inequalities(planes);
            // Находим вершины многогранника
            vertex_search(planes, number_of_planes, vertices);
            // Выводим вершины многранника в поток
            output_vertices(vertices, vertices_and_name);
            // Построим полиэдральный граф двумя способами
            graph_construction_and_output(planes, vertices_and_name);
        }
    }
    // Рассматриваем случай, когда пользователь указал
    // два файла (задание B3)
    else
    {
        // 1 файл содержит множество точек
        if (buff1 == 'V')
        {
            // Выводим координаты считанных точек в поток
            std::cout << "\nCoordinates of the points:\n";
            for (int i=0; i<number_of_vertex1; ++i)
            {
                current_point = points1[i];
                std::cout << current_point.x << " " <<
                current_point.y << " " << current_point.z << "\n";
            }
            std::cout << "\n";

            // Строим выпуклую оболочку
            build_a_polyhedron(number_of_vertex1, points1, equation_of_the_plane1);
            // Проверяем случай, когда в системе менее 4 неравенств
            // (в многраннике не может быть менее 4 граней)
            if (equation_of_the_plane1.size() < 4)
            {
                std::cout << "There are less than 4 inequalities in the system\n";
                return 0;
            }
            output_inequalities(equation_of_the_plane1);

            // Учитываю знак: если неравенство было со знаком >=, то меняю
            // коэффициенты на противоположный, чтобы получить неравенство вида <=
            std::vector <struct plane> equation_of_the_plane_tmp_1(equation_of_the_plane1.size());
            for (int i=0; i<equation_of_the_plane1.size(); ++i)
            {
               struct plane plane_tmp = equation_of_the_plane1[i];
               if (plane_tmp.sign == 1)
               {
                   plane_tmp.A = -1*plane_tmp.A;
                   plane_tmp.B = -1*plane_tmp.B;
                   plane_tmp.C = -1*plane_tmp.C;
                   plane_tmp.D = -1*plane_tmp.D;
               }
               equation_of_the_plane_tmp_1[i] = plane_tmp;
            }

            // Находим вершины многранника (задание B1)
            vertex_search(equation_of_the_plane_tmp_1, equation_of_the_plane_tmp_1.size(), vertices1);
            // Выводим вершины многранника в поток
            output_vertices(vertices1, vertices_and_name1);
            // Построим полиэдральный граф двумя способами
            graph_construction_and_output(equation_of_the_plane1, vertices_and_name1);
        }
        // 1 файл содержит систему неравенств
        if (buff1 == 'H')
        {
            // Выводим систему неравенств в поток в форматированном виде
            output_inequalities(planes1);
            // Находим вершины многогранника
            vertex_search(planes1, number_of_planes1, vertices1);
            // Выводим вершины многранника в поток
            output_vertices(vertices1, vertices_and_name1);
            // Построим полиэдральный граф двумя способами
            graph_construction_and_output(planes1, vertices_and_name1);
        }
        // 2 файл содержит множество точек
        if (buff2 == 'V')
        {
            // Выводим координаты считанных точек в поток
            std::cout << "\nCoordinates of the points:\n";
            for (int i=0; i<number_of_vertex2; ++i)
            {
                current_point = points2[i];
                std::cout << current_point.x << " " <<
                current_point.y << " " << current_point.z << "\n";
            }
            std::cout << "\n";

            // Строим выпуклую оболочку
            build_a_polyhedron(number_of_vertex2, points2, equation_of_the_plane2);
            // Проверяем случай, когда в системе менее 4 неравенств
            // (в многраннике не может быть менее 4 граней)
            if (equation_of_the_plane2.size() < 4)
            {
                std::cout << "There are less than 4 inequalities in the system\n";
                return 0;
            }
            output_inequalities(equation_of_the_plane2);

            // Учитываю знак: если неравенство было со знаком >=, то меняю
            // коэффициенты на противоположный, чтобы получить неравенство вида <=
            std::vector <struct plane> equation_of_the_plane_tmp_2(equation_of_the_plane2.size());
            for (int i=0; i<equation_of_the_plane2.size(); ++i)
            {
               struct plane plane_tmp = equation_of_the_plane2[i];
               if (plane_tmp.sign == 1)
               {
                   plane_tmp.A = -1*plane_tmp.A;
                   plane_tmp.B = -1*plane_tmp.B;
                   plane_tmp.C = -1*plane_tmp.C;
                   plane_tmp.D = -1*plane_tmp.D;
               }
               equation_of_the_plane_tmp_2[i] = plane_tmp;
            }

            // Находим вершины многранника (задание B1)
            vertex_search(equation_of_the_plane_tmp_2, equation_of_the_plane_tmp_2.size(), vertices2);
            // Выводим вершины многранника в поток
            output_vertices(vertices2, vertices_and_name2);
            // Построим полиэдральный граф двумя способами
            graph_construction_and_output(equation_of_the_plane2, vertices_and_name2);
        }
        // 2 файл содержит систему неравенств
        if (buff2 == 'H')
        {
            // Выводим систему неравенств в поток в форматированном виде
            output_inequalities(planes2);
            // Находим вершины многогранника
            vertex_search(planes2, number_of_planes2, vertices2);
            // Выводим вершины многранника в поток
            output_vertices(vertices2, vertices_and_name2);
            // Построим полиэдральный граф двумя способами
            graph_construction_and_output(planes2, vertices_and_name2);
        }

        // Определяем, пересекаются два многранника или нет (задание B3)
        collision_detection(vertices_and_name1, vertices_and_name2);
    }

    return 0;
}
